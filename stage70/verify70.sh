#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$stage:${LEAN_PATH:-}"
cd "$stage"
python generate70.py
python check_frontier70.py
for f in HalfPolynomial70 HalfTail70 SquareRoot70 SquareGap70 Frontier70; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
