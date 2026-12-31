#!/usr/bin/env bash
# Genuine Lean checker compiled from its existing Lean source.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$PWD"
lean --version | grep '4.24.0'
bash stage53/build_native53.sh
export LEAN_PATH="$(printf '%s:' "$ROOT"/stage{49,50,51,52,53,54,55,56,57})"
build(){ local f="$1"; local dir="${f%/*}" mod="${f##*/}"; (cd "$dir" && lean -o "${mod%.lean}.olean" "$mod"); }
for f in stage49/PrimeCheck49.lean stage50/FullCoverage50.lean stage50/Compose50.lean stage50/FinalChain50.lean stage50/Logic50.lean \
stage52/Projection52.lean stage52/Grouped52.lean stage52/Common17_52.lean stage52/Verified52.lean \
stage51/Plans51.lean stage51/RootCoverage51.lean stage51/ParentData51.lean stage51/BundleCoverage51.lean \
stage53/Cover17_53.lean stage53/Scope53.lean stage53/Scope29_53.lean \
stage54/Dyadic54.lean stage54/ReducedCore54.lean stage54/Round13Core54.lean stage54/FreshChain54.lean stage54/Normalization54.lean \
stage54/AuxPrime54.lean stage54/Links11_54.lean stage54/Links13_54.lean; do build "$f"; done
