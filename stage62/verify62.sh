#!/usr/bin/env bash
# Run from repository root with Mathlib v4.24.0 / Lean 4.24.0 and LEAN_PATH configured
# e.g. export LEAN_PATH="$(cd /path/to/mathlib && lake env printenv LEAN_PATH)"
set -euo pipefail
if [[ $# -ge 1 ]]; then src="$(realpath "$1")"; fi
stage="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$stage:${LEAN_PATH:-}"
cd "$stage"
for f in PrimeMatveev62 InverseCap62 Superelliptic62; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
if [[ $# -ge 1 ]]; then
  python build_core.py "$src"
  LEAN_PATH="$LEAN_PATH:$src" lean -o TransferSalto62.olean TransferSalto62.lean > TransferSalto62.log 2>&1
  cat TransferSalto62.log
  ! grep -Eq 'sorryAx|error:' TransferSalto62.log
fi
