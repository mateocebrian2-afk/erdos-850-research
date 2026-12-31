#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$stage:${LEAN_PATH:-}"
cd "$stage"
for f in AbcBudget63 RecoverShift63 Spacing63; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
python reconstruct63.py
