#!/usr/bin/env bash
# Run from stage53 with Lean 4.24.0 and leanc on PATH.
# No handwritten C or external result is trusted: the generated C is
# emitted by Lean from the same definitions used by native_decide.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p native
(cd ../stage51
 export LEAN_PATH=.
 for f in Sieve51 Sound51 Parent51; do lean -o "$f.olean" -c "../stage53/native/$f.c" "$f.lean"; done
 for f in Lift51 DigitCert51 Bridge51; do lean -o "$f.olean" "$f.lean"; done
)
(cd ../stage52
 export LEAN_PATH=.:../stage51
 for f in Cache52 Hybrid52 HybridSound52; do lean -o "$f.olean" -c "../stage53/native/$f.c" "$f.lean"; done
)
export LEAN_PATH=.:../stage52:../stage51
for f in Lazy53 Dense53 Fast53 Pure53; do lean -o "$f.olean" -c "native/$f.c" "$f.lean"; done
(cd native
 leanc -DLEAN_EXPORTING -O3 -fPIC -shared -o Pure53.so Sieve51.c Sound51.c Parent51.c Cache52.c Hybrid52.c HybridSound52.c Lazy53.c Dense53.c Fast53.c Pure53.c
)
# --plugin initializes the exact compiled Lean module using its module-name initializer.
# Without the plugin, native_decide can re-run the same Boolean computations, more slowly.
