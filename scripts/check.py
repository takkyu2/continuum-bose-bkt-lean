#!/usr/bin/env python3
"""Offline static source, metadata, and SHA-256 manifest audit (no Lean required)."""

import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)

TOOLCHAIN = "leanprover/lean4:v4.36.0"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
LICENSE_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
PERSON = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
BAN = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe|extern)\b")
IMPORTS = re.compile(r"^(?:public )?import (?:all )?([\w.]+)", re.M)

SUPPORT = tuple(map(Path, (
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff",
    "LICENSE",
    "NOTICE",
    "comparator.json",
    "formalization.yaml",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "scripts/check.py",
    "scripts/verify.py",
    "scripts/verify.sh",
    "scripts/reference/axioms.out",
    "scripts/reference/build.out",
    "scripts/reference/metadata.out",
    "scripts/reference/replay.out",
    "scripts/reference/snapshot.out",
)))


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load_json_unique(path):
    def unique(pairs):
        out = {}
        for k, v in pairs:
            require(k not in out, f"Duplicate JSON key in {path}: {k}")
            out[k] = v
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def release_files():
    for folder, subdirs, names in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git", "__pycache__"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink: {folder}/{d}")
        for name in sorted(names):
            if name in (".git", ".DS_Store"):
                continue
            path = Path(folder, name)
            require(path.is_file() and not path.is_symlink(), f"Non-regular file: {path}")
            yield path


def has_module_header(text):
    idx = 0
    while idx < len(text):
        if text[idx] in " \r\n":
            idx += 1
        elif text.startswith("--", idx):
            end = text.find("\n", idx + 2)
            idx = len(text) if end < 0 else end + 1
        elif text.startswith("/-", idx) and not text.startswith(("/--", "/-!"), idx):
            end = text.find("-/", idx + 2)
            if end < 0:
                return False
            idx = end + 2
        else:
            return text.startswith("module\n", idx) or text.startswith("module ", idx)
    return False


def audit():
    require(read("lean-toolchain").strip() == TOOLCHAIN, "Unexpected lean-toolchain")
    require(sha256("LICENSE") == LICENSE_SHA256, "Unexpected LICENSE digest")
    deps = load_json_unique("lake-manifest.json")["packages"]
    require([(p["inputRev"], p["rev"]) for p in deps if p["name"] == "mathlib"] == [("v4.36.0", MATHLIB_REV)],
            "Unexpected pinned Mathlib revision")

    cfg = load_json_unique("comparator.json")
    require("external_kernels" not in cfg, "comparator.json must omit external_kernels")
    targets = cfg["theorem_names"]
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=targets, permitted_axioms=AXIOMS), "Unexpected comparator.json")
    require(len(targets) == 121 and len(set(targets)) == 121, f"Expected 121 unique targets, got {len(targets)}")

    meta = load_json_unique("formalization.yaml")
    project = meta["project"]
    require(meta["version"] == "v0.4", "Expected formalization.yaml v0.4")
    require(project["license"] == "Apache-2.0", "Expected Apache-2.0 license")
    require(project["authors"] == [PERSON] and project["responsible_maintainers"] == [PERSON],
            "Unexpected author/maintainer person record")
    require(0 < len(project["name"]) <= 300 and 0 < len(project["description"]) <= 10000,
            "Project name or description length out of range")
    require(meta["alignment"] == {"targets": targets}, "alignment.targets mismatch")
    require(meta["status"]["sorry_count"] == 0 and meta["status"]["sorry_in_definitions"] == 0
            and meta["status"]["axioms"] == AXIOMS, "status mismatch")
    results = meta["status"]["main_results"]
    require([r["declaration"] for r in results] == targets, "main_results mismatch")
    for r in results:
        require(r["file"] == "Solution.lean" and r["sorry_count"] == 0 and r["axioms"] == AXIOMS
                and r["comparator_config"] == "comparator.json" and r["literature_dependencies"] == [],
                f"Invalid main_results entry: {r['declaration']}")

    cff = read("CITATION.cff")
    require(f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
            and 'repository-code: "https://github.com/takkyu2/continuum-bose-bkt-lean"' in cff
            and "license: Apache-2.0" in cff
            and f'https://orcid.org/{PERSON["orcid"]}' in cff, "CITATION.cff mismatch")

    axioms_decls = re.findall(r"^#print axioms (\S+)$", read("Axioms.lean"), re.M)
    require(axioms_decls == targets, "Axioms.lean target list mismatch")

    files = list(release_files())
    total_bytes = sum(p.stat().st_size for p in files)
    require(total_bytes <= 524_288_000, f"Repository size {total_bytes} exceeds 500 MiB")
    require(Path("formalization.yaml").stat().st_size <= 256 * 1024, "formalization.yaml exceeds 256 KiB")
    for cap_file in ("comparator.json", "lakefile.toml", "LICENSE"):
        require(Path(cap_file).stat().st_size <= 1024 * 1024, f"{cap_file} exceeds 1 MiB")

    lean_files = sorted(p for p in files if p.suffix == ".lean")
    require(len(lean_files) == 2898, f"Expected 2898 Lean files, found {len(lean_files)}")

    graph = {}
    max_lines = 0
    total_lines = 0
    for path in lean_files:
        text = read(path)
        lines = text.splitlines()
        total_lines += len(lines)
        max_lines = max(max_lines, len(lines))
        require(has_module_header(text), f"Missing module header: {path}")
        require(len(lines) <= 10_000, f"Exceeds 10,000 lines: {path}")
        mod = ".".join(path.with_suffix("").parts)
        deps_mod = IMPORTS.findall(text)
        graph[mod] = {m for m in deps_mod if m.split(".")[0] != "Mathlib"}
        if mod == "Challenge":
            require(deps_mod == ["Mathlib"], "Challenge.lean must import only Mathlib")
            require(len(lines) <= 1000 and path.stat().st_size <= 102_400, "Challenge.lean exceeds Palomar limit")
            holes = re.findall(r"^theorem (\w+)\b(?:(?!^theorem ).)*? := by sorry$", text, re.M | re.S)
            require([n.rsplit(".", 1)[-1] for n in targets] == holes, "Challenge.lean theorem targets mismatch")
            require(text.count(" := by sorry\n") == len(targets), "Unexpected sorry count in Challenge.lean")
            text = text.replace(" := by sorry\n", "\n")
        require(not BAN.search(text), f"Disallowed token in {path}")

    seen, queue = set(), ["Solution"]
    while queue:
        mod = queue.pop()
        require(mod in graph and mod != "Challenge", f"Invalid Solution dependency: {mod}")
        if mod not in seen:
            seen.add(mod)
            queue.extend(graph[mod])
    require(seen == set(graph) - {"Challenge", "Axioms"}, "Unused or unreachable Lean module")

    # Verify scripts/reference/snapshot.out digest matches current core inputs
    snap_digest = hashlib.sha256()
    core_inputs = sorted(lean_files + [Path(p) for p in (
        "comparator.json", "formalization.yaml", "lean-toolchain", "lakefile.toml",
        "lake-manifest.json", "LICENSE", "NOTICE")])
    for p in core_inputs:
        snap_digest.update(f"{sha256(p)}  {p.as_posix()}\n".encode("utf-8"))
    expected_snap = (
        f"lean files {len(lean_files)}\n"
        f"solution closure {len(seen)}\n"
        f"challenge statements {len(targets)}\n"
        f"solution holes 0\n"
        f"input sha256 {snap_digest.hexdigest()}\n"
    )
    require(read("scripts/reference/snapshot.out") == expected_snap,
            "scripts/reference/snapshot.out does not match current core inputs")

    lean_hash = hashlib.sha256()
    for p in lean_files:
        lean_hash.update(f"{sha256(p)}  {p.as_posix()}\n".encode("utf-8"))

    manifest_paths = sorted(set(lean_files) | set(SUPPORT), key=lambda p: p.as_posix())
    manifest_lines = [f"{sha256(p)}  {p.as_posix()}\n" for p in manifest_paths]
    inputs_hash = hashlib.sha256("".join(manifest_lines).encode("utf-8")).hexdigest()

    return {
        "total_files": len(files),
        "total_bytes": total_bytes,
        "lean_files": len(lean_files),
        "lean_lines": total_lines,
        "max_lines": max_lines,
        "solution_closure": len(seen),
        "lean_sha256": lean_hash.hexdigest(),
        "inputs_sha256": inputs_hash,
        "snapshot_sha256": snap_digest.hexdigest(),
        "manifest_lines": manifest_lines,
    }


def main():
    args = sys.argv[1:]
    info = audit()
    manifest_file = Path("docs/verification/sources.sha256")
    if args == ["--write-manifest"]:
        manifest_file.parent.mkdir(parents=True, exist_ok=True)
        manifest_file.write_text("".join(info["manifest_lines"]), encoding="utf-8")
        print(f"Wrote {manifest_file} ({len(info['manifest_lines'])} entries)")
    elif args == ["--manifest"]:
        require(manifest_file.is_file(), f"Missing {manifest_file}")
        require(read(manifest_file) == "".join(info["manifest_lines"]),
                f"{manifest_file} does not match current files")
        print("Manifest verified.")
    elif args:
        raise SystemExit("Usage: scripts/check.py [--manifest | --write-manifest]")

    print(f"Project: {info['total_files']} files, {info['total_bytes']:,} bytes")
    print(f"Lean: {info['lean_files']} files, {info['lean_lines']:,} lines (max {info['max_lines']}), "
          f"solution closure {info['solution_closure']}")
    print(f"lean-sha256: {info['lean_sha256']}")
    print(f"snapshot-input-sha256: {info['snapshot_sha256']}")
    print(f"inputs-sha256 ({len(info['manifest_lines'])} inputs): {info['inputs_sha256']}")


if __name__ == "__main__":
    main()
