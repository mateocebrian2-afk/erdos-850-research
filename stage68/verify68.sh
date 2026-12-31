#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
src="$(realpath "$1")"
bash "$stage/../stage67/verify67.sh" "$src"
export LEAN_PATH="$stage:$stage/../stage67:$stage/../stage66:$stage/../stage65:$src:${LEAN_PATH:-}"
cd "$stage"
python frontier68.py
for f in NegativeTail68 PTail68 LowPlan68 LowArithmetic68 MediumPlan68 FiniteLowHeight68 HeightBudget68 Frontier68; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
