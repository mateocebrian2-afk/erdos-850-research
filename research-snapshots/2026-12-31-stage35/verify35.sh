#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:${LEAN_PATH:-}"
compile() {
  local m="$1"
  lean -j1 -s 65536 -o "$m.olean" "$m.lean" > "$m.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$m.log"; then cat "$m.log"; exit 1; fi
}
for m in Core35 Affine35 Envelope35 Quadrature35 Adapter3335 Adapter3435 ErrorSize35 Cache35 Cache3335; do
  compile "$m"
done
# Ensure the required Check**34, CheckParams34 and Cierre34 modules have
# been compiled using the stage 34 sources and dependency path first.
for i in {00..09}; do compile Cached33_$i; done
compile Closed33_35
compile Audit34_35
for i in 01 02 03 04 05 06 08 09; do compile Rapid34_$i; done
compile Final35
compile Statement35
