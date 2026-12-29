"""One fixed-order comparison for each independent verification task."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from time import monotonic

ROOT = Path.cwd()
PALOMAR = Path(os.environ.get("PALOMAR_SUBMISSION", "/opt/palomar/PalomarSubmission"))
CON_RON = Path(os.environ.get("CON_RON", "/opt/palomar/bin/con-ron")).resolve()
EXPECTED = ROOT / "scripts/reference"
JOBS = int(os.environ["JOBS"])
TOOLCHAIN = "leanprover/lean4:v4.36.0"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
LICENSE = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
CONFIG = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
TARGETS = CONFIG["theorem_names"]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def output(name, lines):
    (LOG / (name + ".out")).write_text("".join(line + "\n" for line in lines), encoding="utf-8")


def run(name, command, *, seconds, env=None):
    log = LOG / (name + ".log")
    timer = ["/usr/bin/time", "-v", "-o", str(LOG / (name + ".time"))]
    with log.open("wb") as stream:
        status = sp.run(timer + ["timeout", str(seconds)] + command, stdout=stream,
                        stderr=sp.STDOUT, env=env).returncode
    check(status == 0, f"{name} exited {status}, see {log}")
    return log.read_text(errors="replace")


def snapshot():
    from scripts.source_requirements import inspect_lean_sources

    files = []
    for base, dirs, names in os.walk("."):
        if base == ".":
            dirs[:] = [d for d in dirs if d not in {".lake", ".git"}]
        for d in dirs:
            check(not (Path(base) / d).is_symlink(), f"linked directory {d}")
        for name in names:
            p = Path(base) / name
            if str(p) != ".git":
                check(p.is_file() and not p.is_symlink(), f"not a regular file {p}")
                files.append(p)

    size = sum(p.stat().st_size for p in files)
    (LOG / "snapshot.log").write_text(f"project files {len(files)} bytes {size}\n", encoding="utf-8")
    check(size <= 524288000, "public size limit")
    check(sha(Path("LICENSE")) == LICENSE, "Apache-2.0 license digest")
    check(Path("lean-toolchain").read_text(encoding="utf-8").strip() == TOOLCHAIN, "toolchain mismatch")
    sources = sorted(p for p in files if p.suffix == ".lean")
    audit, issues = inspect_lean_sources(ROOT)
    check(not issues and audit["files_checked"] == len(sources), (audit, issues))
    forbidden = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe|extern)\b")
    imports = re.compile(r"^(?:public )?import (?:all )?([\w.]+)", re.M)
    graph = {}
    digest = hashlib.sha256()
    for path in sources:
        text = path.read_text(encoding="utf-8")
        mod = ".".join(path.with_suffix("").parts)
        graph[mod] = {m for m in imports.findall(text) if m.split(".")[0] != "Mathlib"}
        if mod == "Challenge":
            check(imports.findall(text) == ["Mathlib"], "noncanonical challenge import")
            check(len(text.splitlines()) <= 1000 and path.stat().st_size <= 102400, "challenge size")
            holes = re.findall(r"^theorem (\w+)\b(?:(?!^theorem ).)*? := by sorry$", text, re.M | re.S)
            check([n.rsplit(".", 1)[-1] for n in TARGETS] == holes, "challenge targets")
            check(all(n.startswith(("BoseGas2D.Gas.", "Bulk.")) for n in TARGETS), "target namespace")
            check(text.count(" := by sorry\n") == len(TARGETS), "extra challenge placeholder")
            text = text.replace(" := by sorry\n", "\n")
        check(not forbidden.search(text), f"disallowed token in {path}")

    seen, queue = set(), ["Solution"]
    while queue:
        mod = queue.pop()
        check(mod in graph and mod != "Challenge", f"invalid dependency {mod}")
        if mod not in seen:
            seen.add(mod)
            queue.extend(graph[mod])
    check(seen == graph.keys() - {"Challenge", "Axioms"}, "unexpected extra Lean module")
    for path in sorted(sources + [Path(p) for p in (
            "comparator.json", "formalization.yaml", "lean-toolchain", "lakefile.toml",
            "lake-manifest.json", "LICENSE", "NOTICE")]):
        digest.update(f"{sha(path)}  {path}\n".encode())
    output("snapshot", [f"lean files {len(sources)}", f"solution closure {len(seen)}",
                        f"challenge statements {len(TARGETS)}", "solution holes 0",
                        "input sha256 " + digest.hexdigest()])


def metadata():
    from scripts.submission_contract import load_formalization_metadata
    from scripts.verify_submission import load_comparator_config

    cfg = load_comparator_config(Path("comparator.json"))
    check(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                      theorem_names=TARGETS, permitted_axioms=AXIOMS), "unexpected configuration")
    meta = load_formalization_metadata(Path("formalization.yaml"))
    check(meta["version"] == "v0.4", "metadata version")
    check(meta["alignment"]["targets"] == TARGETS, "alignment")
    check(meta["status"]["axioms"] == AXIOMS and meta["status"]["sorry_count"] == 0, "status")
    results = meta["status"]["main_results"]
    check([r["declaration"] for r in results] == TARGETS, "metadata targets")
    for r in results:
        check(r["file"] == "Solution.lean" and r["axioms"] == AXIOMS and r["sorry_count"] == 0,
              f"unexpected metadata for {r['declaration']}")
    check(TARGETS and len(TARGETS) == len(set(TARGETS)), "duplicate or missing targets")
    revision = json.loads((PALOMAR / "checker-revisions.json").read_text(encoding="utf-8"))["checkers"][TOOLCHAIN]
    check(sha(CON_RON) == revision["binary_sha256"]["con-ron"], "wrong con-ron")
    output("metadata", ["formalization v0.4", f"targets {len(TARGETS)}", "external kernels omitted",
                        "con-ron sha256 " + sha(CON_RON)])


def build():
    text = run("build", ["lake", "build", "Challenge", "Solution"], seconds=16500)
    check("Build completed successfully" in text, "unsuccessful build")
    output("build", [TOOLCHAIN, "Challenge and Solution built"])


def axioms():
    text = run("axioms", ["lake", "env", "lean", "-j1", "Axioms.lean"], seconds=600)
    matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    check([name for name, _ in matches] == TARGETS, "incomplete axiom report")
    for name, values in matches:
        check(sorted(v.strip() for v in values.split(",")) == sorted(AXIOMS), f"axioms of {name}")
    output("axioms", [f"{name} [{', '.join(AXIOMS)}]" for name, _ in matches])


def replay():
    check("external_kernels" not in CONFIG, "submitted kernels")
    cfg = dict(CONFIG, external_kernels={"con-ron": [str(CON_RON), "--jobs=2", "--verified"]})
    cpus = sorted(os.sched_getaffinity(0))
    affinity = ",".join(str(cpus[i % len(cpus)]) for i in range(min(2, len(cpus))))
    with tempfile.TemporaryDirectory(dir=LOG) as work:
        file = Path(work) / "config.json"
        file.write_text(json.dumps(cfg), encoding="utf-8")
        text = run("replay", ["taskset", "-c", affinity, "lake", "comparator", "--config", str(file)],
                   seconds=3600, env=dict(os.environ, TMPDIR=work))
    exports = re.findall(r"^Exporting #\[(.*)\] from (Challenge|Solution)$", text, re.M)
    check(sorted(module for _, module in exports) == ["Challenge", "Solution"], "module exports")
    for declarations, module in exports:
        names = [n for n in declarations.split(", ") if n.startswith(("BoseGas2D.Gas.", "Bulk."))]
        check(names == TARGETS, f"unexpected theorem list exported from {module}")
    counts = re.findall(r"^con-ron: accepted ([1-9]\d*) declarations \(--verified\)$", text, re.M)
    check(len(counts) == 1 and int(counts[0]) >= len(TARGETS), "missing verified replay count")
    names = re.findall(r"^(.+) kernel accepts the solution$", text, re.M)
    check(sorted(names) == ["Lean default", "con-ron"], "missing or unexpected kernel")
    check("Your solution is okay!" in text.splitlines(), "comparator did not accept")
    (LOG / "replay.stats").write_text(f"targets {len(TARGETS)}\nverified declarations {counts[0]}\n", encoding="utf-8")
    output("replay", ["con-ron --jobs=2 --verified accepted", "Lean default accepted",
                      "Your solution is okay!"])


def main():
    start = monotonic()
    print("Logs", LOG, flush=True)
    order = [snapshot, metadata, build, axioms, replay]
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        first = [pool.submit(job) for job in order[:3]]
        for task in first:
            task.result()
        last = [pool.submit(job) for job in order[3:]]
        for task in last:
            task.result()

    for job in order:
        name = job.__name__ + ".out"
        sp.run(["cmp", str(EXPECTED / name), str(LOG / name)], check=True)
        print(f"PASS {name}", flush=True)
    print(f"Elapsed {monotonic() - start:.1f}s", flush=True)


if __name__ == "__main__":
    sys.path.insert(0, str(PALOMAR))
    (ROOT / ".lake").mkdir(exist_ok=True)
    LOG = Path(tempfile.mkdtemp(prefix="verify.", dir=ROOT / ".lake"))
    main()
