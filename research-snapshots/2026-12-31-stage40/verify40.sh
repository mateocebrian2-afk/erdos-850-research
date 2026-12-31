#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
prev38="$(realpath "${STAGE38_DIR:-../2026-12-31-stage38}")"
prev39="$(realpath "${STAGE39_DIR:-../../2026-12-31-stage39}")"
export LEAN_PATH="$(pwd):$prev38:$prev39${LEAN_PATH:+:$LEAN_PATH}"
for f in Wronskian40 HomWronskian40 Large40 FiveMod40 Five40 Bessel40 PrimeBessel40 PrimeIntegral40 PrimeStrip40; do
  lean -j2 -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  if grep -q 'sorryAx' "$f.log"; then echo "sorryAx in $f" >&2; exit 1; fi
  echo "PASS $f"
done
