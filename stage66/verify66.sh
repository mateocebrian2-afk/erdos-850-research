#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$stage:$stage/../stage65:${LEAN_PATH:-}"
cd "$stage/../stage65"
lean -o DetValuations65.olean DetValuations65.lean > DetValuations65.log 2>&1
cd "$stage"
for f in BinomialTail66 InverseGap66 LowHeightRemainder66; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
python audit66.py
