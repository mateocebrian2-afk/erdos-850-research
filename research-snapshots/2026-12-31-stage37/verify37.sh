#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}"
for m in Bridge37 Gcd37 Second37 Product37 General37 Height37; do
  lean -j1 -s 65536 -o "$m.olean" "$m.lean" > "$m.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$m.log"; then cat "$m.log"; exit 1; fi
done
