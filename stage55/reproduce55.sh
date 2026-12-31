#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$PWD"
: "${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to a Lake project with Mathlib v4.24.0 and cache built}"
export LEAN_PATH="$ROOT/stage55:$ROOT/stage54:$ROOT/stage53:$ROOT/stage52:$ROOT/stage51:$ROOT/stage50:$ROOT/stage49:$(cd "$MATHLIB_PROJECT" && lake env printenv LEAN_PATH)"
build() { local dir="${1%/*}" mod="${1##*/}"; (cd "$dir" && lean -o "${mod%.lean}.olean" "$mod"); }
for module in \
 stage49/PrimeCheck49.lean stage51/Sieve51.lean stage51/Sound51.lean \
 stage51/Parent51.lean stage51/Lift51.lean stage51/PowSound51.lean \
 stage55/Prime55.lean stage55/Arithmetic55.lean stage50/Logic50.lean \
 stage55/Binary55.lean stage55/Good55.lean stage50/FullCoverage50.lean \
 stage50/Compose50.lean stage50/FinalChain50.lean stage54/FreshChain54.lean \
 stage52/Projection52.lean stage52/Grouped52.lean stage54/Normalization54.lean \
 stage55/LocalFacts55.lean stage51/Inverse51.lean stage51/OrbitSound51.lean \
 stage51/LocalBridge51.lean stage55/Small55.lean stage55/Direct55.lean \
 stage55/QFilter55.lean stage54/Dyadic54.lean stage55/Input55.lean \
 stage52/Cache52.lean stage52/Hybrid52.lean stage52/HybridSound52.lean \
 stage55/Plan55.lean stage54/AuxPrime54.lean stage51/Plans51.lean \
 stage55/Registry55.lean stage55/Prepare55.lean stage55/Spec55.lean
do build "$module"; done
build stage55/ScopeData55.lean
build stage55/ScopeBridge55.lean
