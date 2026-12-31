#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:${LEAN_PATH:-}"
for m in PrimePower36 Floor36 Binary36 Arithmetic36 Prepared36 Four36 Depth36 Nested36 Normal36 Columns36 Sieve36 Statement36; do
  lean -j1 -s 65536 -o "$m.olean" "$m.lean" > "$m.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$m.log"; then cat "$m.log"; exit 1; fi
done
