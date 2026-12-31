#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./build_native53.sh
(cd ../stage50; LEAN_PATH=. lean -o FullCoverage50.olean FullCoverage50.lean; LEAN_PATH=. lean -o Compose50.olean Compose50.lean; LEAN_PATH=. lean -o FinalChain50.olean FinalChain50.lean)
(cd ../stage52
 export LEAN_PATH=.:../stage50:../stage51:../stage53
 for f in Projection52 Grouped52 Common17_52 Verified52; do lean -o "$f.olean" "$f.lean"; done
 lean --plugin="$(realpath ../stage53/native/Pure53.so)" -o Special52.olean Special52.lean
)
export LEAN_PATH=.:../stage52:../stage51:../stage50
export PLUGIN="$PWD/native/Pure53.so"
lean -o Cover17_53.olean Cover17_53.lean
lean -o Scope53.olean Scope53.lean
lean -o Scope29_53.olean Scope29_53.lean
# Use exact completed status snapshot, ignoring nonzero or interrupted jobs.
awk '$2==0{print $1}' native_*status53.txt | sort -u | xargs -P "${JOBS:-4}" -I{} sh -c 'f="$1"; lean --plugin="$PLUGIN" -o "${f%.lean}.olean" "$f"' _ {}
for f in Certified29Part*.lean; do lean -o "${f%.lean}.olean" "$f"; done
for k in 17 23 19 29; do
 if grep -qx "Certified${k}_53.lean 0" aggregate_status53.txt; then
  lean --plugin="$PLUGIN" -o "Certified${k}_53.olean" "Certified${k}_53.lean"
 fi
done
lean Verified53.lean
lean --plugin="$PLUGIN" -o PlanAudit53.olean PlanAudit53.lean
if grep -qx "MainClosure53.lean 0" aggregate_status53.txt; then lean -o MainClosure53.olean MainClosure53.lean; fi
if [[ -f RootCoverage53.lean ]]; then
 (cd ../stage51
  export LEAN_PATH=.:../stage50
  lean -o Plans51.olean Plans51.lean
  lean -o RootCoverage51.olean RootCoverage51.lean
  while read -r f code rest; do
    if [[ "$code" == 0 ]]; then lean --plugin="$PLUGIN" -o "${f%.lean}.olean" "$f"; fi
  done < <(cat ../stage53/root_status53.txt ../stage53/root_old_status53.txt)
 )
 lean -o RootCoverage53.olean RootCoverage53.lean
 lean --plugin="$PLUGIN" -o Initial53.olean Initial53.lean
 lean -o InitialClosure53.olean InitialClosure53.lean
fi
