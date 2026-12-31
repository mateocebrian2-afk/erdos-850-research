#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
prev="$(realpath "${STAGE38_DIR:-../research-snapshots/2026-12-31-stage38}")"
export LEAN_PATH="$(pwd):$prev${LEAN_PATH:+:$LEAN_PATH}"
for f in Val39 Residue39 Exact39 Den39 Integral39 Common39 Vand39 Link39 Normalize39 Hom39; do
  lean -j2 -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  if grep -q 'sorryAx' "$f.log"; then echo "sorryAx in $f" >&2; exit 1; fi
  echo "PASS $f"
done
