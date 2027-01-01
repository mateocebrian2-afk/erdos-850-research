#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$stage:$stage/../stage73:$stage/../stage72:$stage/../stage71:$stage/../stage70:${LEAN_PATH:-}"
cd "$stage"
python check74.py
# Prior Lean project objects must correspond to the checked source.
for f in NormalizedCore74 HalfNormalized74 HalfFrontier74 GeneralCollision74 HigherNormalized74 OrderRestrict74; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
