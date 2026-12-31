#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
src="$(realpath "$1")"
bash "$stage/../stage68/verify68.sh" "$src"
export LEAN_PATH="$stage:$stage/../stage68:$stage/../stage67:$stage/../stage66:$stage/../stage65:$src:${LEAN_PATH:-}"
cd "$stage"
python certificates69.py
python frontier69.py
for f in RationalPlan69 Inputs69 Blocks69 Frontier69; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
grep -H 'depends on axioms' *.log
