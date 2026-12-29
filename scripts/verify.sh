#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'Usage: scripts/verify.sh' >&2; exit 2; }
[[ $(uname -s) == Linux ]] || { echo 'Run scripts/verify.sh on a Linux x86-64 host with bwrap and con-ron.' >&2; exit 2; }
JOBS=${VERIFY_JOBS:-2}
[[ $JOBS =~ ^[1-4]$ ]] || { echo 'Set VERIFY_JOBS to an integer from 1 to 4.' >&2; exit 2; }
export JOBS
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1 RAYON_NUM_THREADS=2
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH
exec python3 -B scripts/verify.py
