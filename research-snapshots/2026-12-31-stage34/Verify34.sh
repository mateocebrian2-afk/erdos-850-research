#!/usr/bin/env bash
set -euo pipefail
# Set LEAN_PATH to previously compiled stage dependencies plus Mathlib.
# Stage 33 FastCheck** and Final33 also need compilation before Final34.
export LEAN_PATH=".:${LEAN_PATH:-}"
while read -r m; do
  echo "Verifying $m"
  lean -j1 -s 65536 -o "$m.olean" "$m.lean" > "$m.log" 2>&1
  if grep -q 'sorryAx\|error:' "$m.log"; then cat "$m.log"; exit 1; fi
done < orden34.txt
