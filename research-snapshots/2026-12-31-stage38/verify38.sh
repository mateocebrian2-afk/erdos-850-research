#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(pwd)${LEAN_PATH:+:$LEAN_PATH}"
for f in Moment38 Nodes38 Products38 Coeff38 Bridge38 Scale38 Odd38 General38 Det38 Pair38 Height38; do
  lean -j2 -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  if grep -q 'sorryAx' "$f.log"; then echo "sorryAx in $f" >&2; exit 1; fi
  echo "PASS $f"
done
