#!/usr/bin/env bash
# Standalone general #850 results. Run in a Lean 4.24.0 and Mathlib v4.24.0
# environment. No project archives or pre-existing project objects are used.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
modules=(Balance90 GrowthForm90 GrowthSign90 GrowthLocal90 GrowthJoin90 Growth90 General90 Band90 Height90 Nonzero90 Strip90)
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
  python3 -B - <<'PY'
import re, subprocess
from pathlib import Path
lines = ["import Strip90", "open Stage90"]
names = []
for p in sorted(Path('.').glob('*90.lean')):
    for n in re.findall(r'^(?:theorem|lemma)\s+([\w\x27.]+)',p.read_text(),re.M):
        ns = 'Balance.' if n in ('sixPowerObstruction','tripleGap') else 'Nonzero.' if n=='quotientDvd' else ''
        names.append('Stage90.'+ns+n)
lines += ['#print axioms '+n for n in names]
lines.append("""
example {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1)) :
    (y+1 ≤ (x+1)^2 →
      (y*(y+1)*(y+2))^3 < 15147000*(x+1)^17*(excess90 x y)^3) ∧
    ((x+1)^2 ≤ y+1 → y+1 < 15147000*(x+1)*(excess90 x y)^3) :=
  allHeights90 hx hxy hs
example {x y : ℕ} (hx : 15147000 ≤ x+1) (hxy : x < y)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ x+1 ↔ p ∣ y+1))
    (hdiv : ∀ i : ℕ, i ≤ 2 → y+i ∣ (x+i)^5) :
    y+1 < (x+1)^2 ∧ (y*(y+1)*(y+2))^3 < 15147000*(x+1)^17 :=
  oneSided90 hx hxy hs hdiv
example {x y : ℕ} (hx : 0 < x) (hxy : x < y) (h : (y-x)^2 ≤ 5*x*y) :
    ∃ i : ℕ, i ≤ 2 ∧ ∃ p : ℕ, Nat.Prime p ∧
      (5*(x+i).factorization p < (y+i).factorization p ∨
       5*(y+i).factorization p < (x+i).factorization p) :=
  multiplicityFive90 hx hxy h
""")
Path("Audit.lean").write_text("\n".join(lines)+"\n")
p=subprocess.run(["lean","-j2","Audit.lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(p.stdout,end='')
p.check_returncode()
report=re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",p.stdout)
if [n for n,_ in report]!=names or "sorryAx" in p.stdout:
    raise SystemExit("Missing or incomplete axiom report")
native={"Stage90."+n for n in "Balance.sixPowerObstruction Balance.tripleGap multiplicityFive90 twoRegions90 sixthPower90 strip90".split()}
for n,ax in report:
    extra={a.strip() for a in ax.split(',')}-{'Classical.choice','propext','Quot.sound'}
    if extra!=({'Lean.ofReduceBool','Lean.trustCompiler'} if n in native else set()):
        raise SystemExit("Unexpected axioms for "+n)
print(f"PASS. 11 general Lean modules, {len(report)} public theorems, {len(native)} with native_decide.")
PY
  for n in "${modules[@]}"; do cmp "$stage/$n.lean" "$n.lean"; done
}
verify_general 2>&1 | tee "$build/general.log"
cp "$build/general.log" "$stage/general.log"
