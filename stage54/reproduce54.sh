#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ! -f ../stage53/InitialClosure53.olean || ! -f ../stage53/native/Pure53.so ]]; then (cd ../stage53; bash reproduce53.sh);fi
export PLUGIN="$(realpath ../stage53/native/Pure53.so)"
export LEAN_PATH=.:../stage49:../stage50:../stage51:../stage52:../stage53
JOBS="${JOBS:-6}"
(cd ../stage51
 export LEAN_PATH=.:../stage50
 lean -o Plans51.olean Plans51.lean
 lean -o ParentData51.olean ParentData51.lean
 lean --plugin="$PLUGIN" -o BundleCoverage51.olean BundleCoverage51.lean
 awk '$2==0{print $1}' ../stage54/round11_status54.txt ../stage54/extra_status54.txt | sort -u | xargs -P "$JOBS" -I{} sh -c 'f="$1"; lean --plugin="$PLUGIN" -o "${f%.lean}.olean" "$f"' _ {}
)
(cd ../stage49; LEAN_PATH=. lean -o PrimeCheck49.olean PrimeCheck49.lean)
lean -o Dyadic54.olean Dyadic54.lean
lean -o FreshChain54.olean FreshChain54.lean
lean -o Normalization54.olean Normalization54.lean
lean -o ReducedCore54.olean ReducedCore54.lean
lean -o Round13Core54.olean Round13Core54.lean
awk '$2==0{print $1}' round13_status54.txt reduced_status54.txt alt11_status54.txt | sort -u | xargs -P "$JOBS" -I{} sh -c 'f="$1"; lean --plugin="$PLUGIN" -o "${f%.lean}.olean" "$f"' _ {}
for f in Alt11DirectPart*.lean Alt11Part*_54.lean ReducedPart*_54.lean;do lean -o "${f%.lean}.olean" "$f";done
for f in Direct11_54 Links11_54 Direct13_54 Links13_54 Combined11_54 Combined13_54 Extra54 AuxPrime54 PlanRegistry54 AllTables54 NormalizedClosure54;do
 lean --plugin="$PLUGIN" -o "$f.olean" "$f.lean"
done
