#!/usr/bin/env bash
set -euo pipefail
stage="$(cd "$(dirname "$0")" && pwd)"
prev="$stage/../stage63"
export LEAN_PATH="$stage:$prev:${LEAN_PATH:-}"
cd "$prev"
for f in RecoverShift63 Spacing63; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
cd "$stage"
for f in HigherSpacing64 RootRecovery64 InversePair64 DualQ64 CapApplication64; do
  lean -o "$f.olean" "$f.lean" > "$f.log" 2>&1
  cat "$f.log"
  ! grep -Eq 'sorryAx|error:' "$f.log"
done
python reconstruct64.py
