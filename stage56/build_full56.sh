#!/usr/bin/env bash
# Pending complete integration: refuses to use data-only snapshot.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$PWD"
: "${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to the ORIGINAL Residuo15_850 Lake project with compatible Mathlib v4.24.0}"
test -f stage54/NormalizedClosure54.olean || {
  echo "Build the original prior finite certificates (stage54/reproduce54.sh) first." >&2; exit 1;
}
test -f "$MATHLIB_PROJECT/.lake/build/lib/lean/Descenso850.olean" || {
  echo "Run lake build Descenso850 in the original structural project first." >&2; exit 1;
}
python stage56/generate_full_source56.py
export LEAN_PATH="$ROOT/stage56/full:$ROOT/stage56:$ROOT/stage55:$ROOT/stage54:$ROOT/stage53:$ROOT/stage52:$ROOT/stage51:$ROOT/stage50:$ROOT/stage49:$(cd "$MATHLIB_PROJECT" && lake env printenv LEAN_PATH)"
cd stage56/full
for f in ActualSourceDataLink56 ActualOriginalStructureLink56 FullSource56; do lean -o "$f.olean" "$f.lean"; done
