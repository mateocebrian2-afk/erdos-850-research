#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?set LEAN_PATH to all compiled earlier stage directories and Mathlib}"
export LEAN_PATH=".:$LEAN_PATH"
while IFS= read -r module; do
  [ -z "$module" ] && continue
  lean -j1 -s 65536 -o "$module.olean" "$module.lean" 2>&1 | tee "$module.log"
done < orden33.txt
python3 exact33.py | tee exact33.log
if [[ "${1:-}" == "--full" ]]; then
  while IFS= read -r module; do
    [ -z "$module" ] && continue
    lean -j1 -s 65536 -o "$module.olean" "$module.lean" 2>&1 | tee "$module.log"
  done < orden33-certificate.txt
fi
