#!/usr/bin/env bash
# Lean and Lake v4.24.0; Mathlib v4.24.0. No precompiled proof objects are
# included. This checks the verified stage, NOT the pending full source rebuild.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$PWD"
: "${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to a Lake project with Mathlib v4.24.0 and cache built}"
# Previous arithmetic bridge through exact hybrid plans.
bash stage55/reproduce55.sh
# Rebuild the previous finite checker plugin, generated C from Lean.
bash stage53/build_native53.sh
PLUGIN="$ROOT/stage53/native/Pure53.so"
export LEAN_PATH="$ROOT/stage56:$ROOT/stage55:$ROOT/stage54:$ROOT/stage53:$ROOT/stage52:$ROOT/stage51:$ROOT/stage50:$ROOT/stage49:$(cd "$MATHLIB_PROJECT" && lake env printenv LEAN_PATH)"
build() { local dir="${1%/*}" mod="${1##*/}"; (cd "$dir" && lean -o "${mod%.lean}.olean" "$mod"); }
build_native() { local dir="${1%/*}" mod="${1##*/}"; (cd "$dir" && lean --plugin="$PLUGIN" -o "${mod%.lean}.olean" "$mod"); }
for f in stage51/ParentData51.lean stage51/BundleCoverage51.lean stage51/RootCoverage51.lean stage52/Common17_52.lean stage52/Verified52.lean stage53/Cover17_53.lean stage53/Scope53.lean stage53/Scope29_53.lean stage54/ReducedCore54.lean stage54/Round13Core54.lean stage54/Links11_54.lean stage54/Links13_54.lean; do build "$f"; done
# Rechecked original 252 lift certificates and the 38 common/growing rows.
for i in $(seq -w 0 12); do build_native stage51/ParentCert$i.lean; build_native stage51/DigitProof$i.lean; done
build_native stage52/Special52.lean
build_native stage54/Extra54.lean
for i in $(seq -w 0 33); do build_native stage53/NativeGroup0$i.lean; done
for i in 00 01 02 03; do build_native stage53/NativeGrow$i.lean; done
build_native stage53/Certified17_53.lean
for f in LiftBridge56 ExtraBridge56 SpecialBridge56 ScopeRow56 Scope17Bridge56 SpecialActual56 Scope17Closure56 RoundBridge56 SmallSpec56 ScopeRowData56 ScopeDataProof56; do build "stage56/$f.lean"; done
while read -r f; do build "stage56/$f.lean"; done < stage56/round_chunks56.txt
build stage56/RoundData56.lean
while read -r f; do build "stage56/$f.lean"; done < stage56/root_round_chunks56.txt
for f in RootRoundData56 RootRoundProof56 CombinedProof56 Closure56 Cap56 MatveevNumeric56 AnalyticUpper56 Weighted56 Structural56 PrimeLogs56 MatveevExternal56 SourceLink17Test56; do build "stage56/$f.lean"; done
# Re-elaborate verbatim original data definitions in an isolated snapshot.
# This snapshot supplies no old checker results and must not be used by the
# full original-source wrapper.
python stage56/generate_original_snapshot56.py
export LEAN_PATH="$ROOT/stage56/snapshot:$LEAN_PATH"
while read -r f; do build "stage56/snapshot/$f.lean"; done < stage56/snapshot/snapshot_chunks56.txt
build stage56/snapshot/OriginalSnapshot56.lean
build stage56/snapshot/OriginalStructureData56.lean
for f in SourceDataLink56 OriginalStructureLink56 ArchivedAssembly56; do build "stage56/$f.lean"; done
