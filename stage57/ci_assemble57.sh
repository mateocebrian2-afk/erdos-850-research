#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$PWD"
export MATHLIB_PROJECT="$ROOT/Residuo15_850"
# Genuine source dependencies built by the two preceding jobs, never snapshot.
test -f stage54/NormalizedClosure54.olean
test -f "$MATHLIB_PROJECT/.lake/build/lib/lean/Descenso850.olean"
bash stage55/reproduce55.sh
export LEAN_PATH="$ROOT/stage56:$ROOT/stage55:$ROOT/stage54:$ROOT/stage53:$ROOT/stage52:$ROOT/stage51:$ROOT/stage50:$ROOT/stage49:$(cd "$MATHLIB_PROJECT" && lake env printenv LEAN_PATH)"
build(){ local f="$1"; local dir="${f%/*}" mod="${f##*/}"; (cd "$dir" && lean -o "${mod%.lean}.olean" "$mod"); }
for f in LiftBridge56 ExtraBridge56 SpecialBridge56 ScopeRow56 Scope17Bridge56 SpecialActual56 Scope17Closure56 RoundBridge56 SmallSpec56 ScopeRowData56 ScopeDataProof56; do build "stage56/$f.lean"; done
while read -r f; do build "stage56/$f.lean"; done < stage56/round_chunks56.txt
build stage56/RoundData56.lean
while read -r f; do build "stage56/$f.lean"; done < stage56/root_round_chunks56.txt
for f in RootRoundData56 RootRoundProof56 CombinedProof56 Closure56 Cap56 MatveevNumeric56 AnalyticUpper56 Weighted56 Structural56 PrimeLogs56 MatveevExternal56; do build "stage56/$f.lean"; done
bash stage56/build_full56.sh
