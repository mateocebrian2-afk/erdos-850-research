#!/usr/bin/env bash
# From a Lean 4.24.0 / Mathlib v4.24.0 environment with LEAN_PATH set.
# Pass the freshly unpacked original stage29 source directory.
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
src="$(realpath "$1")"
export LEAN_PATH="$stage:$src:$stage/../stage65:$stage/../stage66:${LEAN_PATH:-}"
cd "$stage/../stage65"
lean -o DetValuations65.olean DetValuations65.lean > DetValuations65.log 2>&1
cd "$stage/../stage66"
for f in BinomialTail66 InverseGap66 LowHeightRemainder66; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
cd "$stage"
python build_core67.py "$src"
for f in NegativeTail67 PTail67 Remainder21_67 LowHeightInputs67 LowPlan67 LowHeightClose67; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
