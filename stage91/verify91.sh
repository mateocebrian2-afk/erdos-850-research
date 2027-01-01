#!/usr/bin/env bash
# Run with Lean 4.24.0 and Mathlib v4.24.0 on LEAN_PATH.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
prior=(Balance90 GrowthForm90 GrowthSign90 GrowthLocal90 GrowthJoin90 Growth90 General90 Band90 Height90 Nonzero90 Strip90)
modules=(Product91 Convex91 Mass91 Tail91 Cross91 Cut91 WideCut91 Wide91 Slope91 Even91 Nine91 Power91 SixTotal91 Best91 Saturation91 Pair91 Six91 Seven91 Peaks91 Height91 Bound91 Limit91)
for n in "${prior[@]}"; do cp "$stage/../stage90/$n.lean" .; done
for n in "${modules[@]}"; do cp "$stage/$n.lean" .; done
compile_lean_module() {
  lean -j2 -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { cat "$1.log"; return 1; }
  if grep -Eq 'sorryAx|uses .sorry.|error:' "$1.log"; then cat "$1.log"; return 1; fi
  echo "Built $1"
}
verify_general() {
  lean --version
  lean --version | grep -q 'version 4.24.0,'
  compile_lean_module GrowthForm90
  compile_lean_module GrowthSign90 & sig=$!
  compile_lean_module Band90 & band=$!
  compile_lean_module Nonzero90 & nz=$!
  compile_lean_module Balance90 & bal=$!
  compile_lean_module GrowthLocal90
  compile_lean_module GrowthJoin90
  wait "$sig"
  compile_lean_module Growth90
  wait "$bal"
  compile_lean_module General90
  wait "$band"
  compile_lean_module Height90
  wait "$nz"
  compile_lean_module Strip90
  compile_lean_module Product91
  (compile_lean_module Even91) & even=$!
  (compile_lean_module Pair91; compile_lean_module Seven91
   compile_lean_module Six91; compile_lean_module Peaks91) & peaks=$!
  (compile_lean_module Wide91) & wide=$!
  compile_lean_module Convex91
  compile_lean_module Mass91
  (compile_lean_module Saturation91) & sat=$!
  compile_lean_module Tail91
  compile_lean_module Cross91
  compile_lean_module Cut91
  wait "$wide"; wait "$sat"; wait "$even"
  compile_lean_module Power91 & power=$!
  compile_lean_module Nine91 & nine=$!
  compile_lean_module WideCut91
  compile_lean_module Slope91
  compile_lean_module SixTotal91
  compile_lean_module Height91
  wait "$power"; wait "$nine"; wait "$peaks"
  compile_lean_module Best91
  compile_lean_module Bound91
  compile_lean_module Limit91
  python3 -B - <<'PY'
import re, subprocess
from pathlib import Path
lines = ["import Best91", "import Peaks91", "import Saturation91",
         "import Height91", "import Bound91", "import Limit91", "open Stage91"]
names = []
for p in sorted(Path('.').glob('*91.lean')):
    for n in re.findall(r'^(?:theorem|lemma)\s+([\w\x27.]+)',p.read_text(),re.M):
        names.append('Stage91.'+n)
lines += ['#print axioms '+n for n in names]
lines.append("""
example {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      177*(x+i).factorization p < 34*(y+i).factorization p :=
  improved91 hx hxy hY hs
example {x y : ℕ} (hx : 0 < x) (hxy : x < y) (h2 : 2 ∣ y → 2 ∣ x)
    (h : 211*(x+1)^3 ≤ y+1) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ q.Prime ∧ p≠q ∧
      7*(x+i).factorization p < (y+i).factorization p ∧
      5*(x+j).factorization q < (y+j).factorization q :=
  peaks91 hx hxy h2 h
""")
Path("Audit.lean").write_text("\n".join(lines)+"\n")
p=subprocess.run(["lean","-j2","Audit.lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(p.stdout,end='')
p.check_returncode()
output=p.stdout.replace(" does not depend on any axioms"," depends on axioms: []")
report=re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",output)
if [n for n,_ in report]!=names or "sorryAx" in output:
    raise SystemExit("Missing or incomplete axiom report")
for n,ax in report:
    extra={a.strip() for a in ax.split(',') if a.strip()}-{'Classical.choice','propext','Quot.sound'}
    if extra:
        raise SystemExit("Unexpected axioms for "+n)
print(f"PASS. {len(list(Path('.').glob('*91.lean')))} new modules, {len(report)} public theorems, standard axioms only.")
PY
  for n in "${prior[@]}"; do cmp "$stage/../stage90/$n.lean" "$n.lean"; done
  for n in "${modules[@]}"; do cmp "$stage/$n.lean" "$n.lean"; done
}
verify_general 2>&1 | tee "$build/verification.log"
cp "$build/verification.log" "$stage/verification.log"
if [[ ${1:-} == --quarter ]]; then bash "$stage/verifyQuarter91.sh" --prebuilt; fi
