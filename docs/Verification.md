# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Verify log](verification/verify.log) ·
[Axiom report](verification/axioms.out) ·
[Replay stats](verification/replay.stats) ·
[Timings and export log](verification/timings.txt) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the Linux x86-64 single-pass verification executed on
2026-12-29 UTC (`06:08:08` to `06:17:34` UTC) together with the post-packaging
integrity checks and `PalomarSubmission` static validation on this standalone
repository.

## Observed timings and resource usage

On 2026-12-29 UTC on a Linux x86-64 verification host (`ulimit -c 0`,
`ulimit -Sv 29360128` [28 GiB virtual address space per process],
`VERIFY_JOBS=4`, single-threaded Lean workers), `scripts/verify.sh` ran one
pass covering `snapshot`, `metadata`, `build`, `axioms`, and dual-kernel
`replay`, completing in **565.6 s** with exit code **0** and passing `cmp` on
all five reference outputs ([`verify.log`](verification/verify.log)).

| Step | Elapsed wall time | Peak process RSS (KiB) | Exit code |
| --- | ---: | ---: | ---: |
| Differential build (`lake build Challenge Solution`) | 10.10 s | 1,004,104 | 0 |
| Standard-axiom audit (`lake env lean -j1 Axioms.lean`) | 10.99 s | 3,989,272 | 0 |
| Lake Comparator export and dual-kernel replay | 9 m 15.45 s | 1,998,128 | 0 |

Each row reports GNU `/usr/bin/time -v` values measured with the pinned build
cache present; aggregate concurrent tree RSS, cold clean-build wall time, and
hosted Palomar runner timings are not measured here. Outside the 121
intentional `sorry` slots in `Challenge.lean`, `Solution.lean` and its
dependencies built cleanly with exit code 0 (emitting only non-fatal Mathlib
deprecation and `linter.style.haveILetI` / unused-variable style lint notices).

## Dual-kernel export identity

Lake Comparator exported `Challenge` (`209,316,680` bytes, SHA-256
`7836c21265a174beb8df1e8e71a50a27a1e34eb7eb6ccf6e4b4a09cc9092fb97`) and
`Solution` (`1,212,407,417` bytes, SHA-256
`95241144f75a8a052d961566a6a2ca6eeba494ae066ecac943932aeb36aa0603`) once each
using Lean 4.36.0's `lean4export` (`3.1.0`), using a temporary configuration
adding only `con-ron --jobs=2 --verified` while keeping
[`comparator.json`](../comparator.json) free of `external_kernels`. Process
observation ([`timings.txt`](verification/timings.txt)) confirmed that both
`con-ron` and Lean's default kernel (`leanchecker --silent --from-export`)
received the exact same `Solution` export file (identical inode `14745855`,
byte length, and modification timestamp):

* `con-ron --jobs=2 --verified`: **accepted 99,044 declarations** (`--verified`).
* Lean 4.36.0 default kernel: **accepted the solution**.
* Lake Comparator result: **`Your solution is okay!`** ([`replay.out`](verification/replay.out), [`replay.stats`](verification/replay.stats)).

## Standalone packaging updates after the timed run

All **2,898 `.lean` files** (`Challenge.lean`, `Solution.lean`, `Axioms.lean`,
324 modules in `BoseGas2D/`, 207 modules in `Gas/`, and 2,364 modules in
`Bulk/`) as well as [`comparator.json`](../comparator.json),
[`LICENSE`](../LICENSE), [`NOTICE`](../NOTICE),
[`lean-toolchain`](../lean-toolchain), [`lakefile.toml`](../lakefile.toml), and
[`lake-manifest.json`](../lake-manifest.json) remain **100% byte-for-byte
identical** to the 2026-12-29 UTC Linux VM verified snapshot:

* Invariant `lean-sha256` across all 2,898 `.lean` files:
  `bb1499c96df33d263813e1ad96ed6ae5d22eb3f603321933c474b4b3462f6feb`.

Standalone packaging made only strictly non-Lean updates:

1. **Metadata and release files:** polished [`formalization.yaml`](../formalization.yaml)
   to Palomar v0.4 person-object format referencing Dave Goel's two upstream
   Apache-2.0 repositories (`relationship: "adapts"`) and published background
   literature (`relationship: "background"`), removed references to external
   non-existent note paths, added [`CITATION.cff`](../CITATION.cff),
   [`.gitignore`](../.gitignore), and
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml).
2. **Verification scripts and English documentation:** removed `nice` from
   [`scripts/verify.sh`](../scripts/verify.sh), updated
   [`scripts/reference/snapshot.out`](../scripts/reference/snapshot.out) to
   reflect the updated `formalization.yaml` digest, added the offline manifest
   auditor [`scripts/check.py`](../scripts/check.py), extracted sanitized
   verification logs into [`docs/verification/`](verification/), and replaced
   development notes with the English documentation suite (`README.md`,
   `docs/Proof.md`, `docs/Modules.md`, `docs/Verification.md`).
3. **Post-packaging offline checks:** `python3 -B scripts/check.py --manifest`,
   `sha256sum -c` on [`docs/verification/sources.sha256`](verification/sources.sha256),
   and the official `PalomarSubmission@e6254aed` static validator plus live
   ORCID check ([`registry.log`](verification/registry.log)) all passed.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Linux verification run | 2026-12-29 UTC (`06:08:08` to `06:17:34` UTC), x86-64 Linux |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages) |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `Challenge.lean` SHA-256 (979 lines, 91,433 bytes) | `c27d959b8e8dc903d06d1224a8c6f4270d31d5d9658a7590798cfd0c17d8515c` |
| `Solution.lean` SHA-256 (1,358 lines, 83,157 bytes) | `bc6dd61d59cb996bbc14ab26a48412934ad2159afcfddd3bdb7fd398bab3e666` |
| `Axioms.lean` SHA-256 (125 lines, 5,121 bytes) | `16e30c97c4bcd9c5e60e8b60be746cd43071aa2e6b34c940fee323daf6bb83c9` |
| `comparator.json` SHA-256 (121 targets, no `external_kernels`) | `dcc2ab516b628181495866fb54edb26f1eb0ef84eb40b452145727566746c5c1` |
| Invariant `lean-sha256` (all 2,898 Lean files, unchanged) | `bb1499c96df33d263813e1ad96ed6ae5d22eb3f603321933c474b4b3462f6feb` |
| Pre-packaging VM `snapshot.out` input SHA-256 | `547a371a3f9a2b359148953fd1d4cec90dbcac87fdf0060fcc3db50d48f60993` |
| Final standalone `snapshot.out` input SHA-256 | `902c290ec00a76ea91c413710499f55cde370446954fdc3900ee89fe18280f13` |
| Final standalone `inputs-sha256` (2,915 inputs) | `6326dc4c4c58b5c61e939a9e1ac0ea8ae215d464ac281cf82b4826ce548f83ad` |
| Export `Challenge.ndjson` SHA-256 (`209,316,680` bytes) | `7836c21265a174beb8df1e8e71a50a27a1e34eb7eb6ccf6e4b4a09cc9092fb97` |
| Export `Solution.ndjson` SHA-256 (`1,212,407,417` bytes) | `95241144f75a8a052d961566a6a2ca6eeba494ae066ecac943932aeb36aa0603` |

## PalomarSubmission static checks

Against [`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we ran
`load_formalization_metadata`, `normalized_provenance`, live ORCID record
validation (`2026-12-29T17:41:55Z`), `load_comparator_config`,
`repository_license_file`, `supported_toolchain`, `manifest_packages`, and
`inspect_lean_sources`. As recorded in
[`docs/verification/registry.log`](verification/registry.log), all static
checks passed (`v0.4`, `source-based`, `substantive-development`, 121 targets,
3 standard axioms, no `external_kernels`, verbatim Apache-2.0 `LICENSE`, 9
pinned packages, 2,898 `module` Lean files, `Challenge.lean` at 979 lines /
91,433 bytes with 1 `Mathlib` import).

## Reproducing the verification

Offline static audit and SHA-256 manifest verification (Python 3 only, no Lean required):

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

Full Linux x86-64 verification and dual-kernel Lake Comparator replay with
`elan`, `bubblewrap`, `/opt/palomar/PalomarSubmission`, and
`/opt/palomar/bin/con-ron`:

```sh
lake exe cache get
(ulimit -c 0 && ulimit -Sv 29360128 && VERIFY_JOBS=4 scripts/verify.sh)
```

Hosted Palomar runner timings, cold dependency downloads, and external
editorial review lie outside this local self-assessment.
