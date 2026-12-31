#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
prev38="$(realpath "${STAGE38_DIR:-../2026-12-31-stage38}")"
prev39="$(realpath "${STAGE39_DIR:-../../2026-12-31-stage39}")"
prev40="$(realpath "${STAGE40_DIR:-../2026-12-31-stage40}")"
export LEAN_PATH="$(pwd):$prev38:$prev39:$prev40${LEAN_PATH:+:$LEAN_PATH}"
for f in Link41 Normalize41 Hom41 GenWronskian41 Content41 Cap41 Inverse41 Rect41 Sieve41 Reduction41 Cert41 Close41 CertBig41 CloseBig41; do
  lean -j2 -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  if grep -q 'sorryAx' "$f.log"; then echo "sorryAx in $f" >&2; exit 1; fi
  echo "PASS $f"
done
