#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$stage:$stage/../stage71:$stage/../stage70:${LEAN_PATH:-}"
cd "$stage"
python check72.py
# Prior Stage70/71 proof objects must have been built from their source
# using verify70.sh and verify71.sh in matching Mathlib.
for f in PolyList72 RootPoly72 AnyRoot72 POrder72 QDigits72 QOrder72 Pair72; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
