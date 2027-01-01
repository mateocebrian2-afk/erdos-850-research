#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$stage:$stage/../stage70:${LEAN_PATH:-}"
cd "$stage"
python generateHigh71.py
python check_frontier71.py
cd ../stage70
for f in HalfPolynomial70 HalfTail70 SquareRoot70 SquareGap70 Frontier70; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
cd "$stage"
for f in RootCore71 SquareBudget71 RefinedFrontier71 HighPolynomial71 HighTail71 HigherGap71 OrderRestriction71; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
