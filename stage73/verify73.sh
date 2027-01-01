#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$stage:$stage/../stage71:$stage/../stage70:${LEAN_PATH:-}"
cd "$stage"
python check73.py
# The exact preceding stage70/71 modules must have been built in the same Lean/Mathlib.
for f in TwoCollision73 AnySign73 SquareBoth73 Frontier73; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
