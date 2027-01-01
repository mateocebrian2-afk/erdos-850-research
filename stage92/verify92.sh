#!/usr/bin/env bash
# Linux, Lean and leanc 4.24.0, Mathlib v4.24.0 on LEAN_PATH, Python 3.
# Both shared libraries are built here exclusively from Lean-generated C.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
prev90=(Balance90 GrowthForm90 GrowthSign90 GrowthLocal90 GrowthJoin90 Growth90 General90 Band90 Height90 Nonzero90 Strip90)
prev91=(Product91 Convex91 Mass91 Tail91 Cross91 Cut91 WideCut91 Wide91 Slope91 Even91 Nine91 Power91 SixTotal91 Best91 Pair91 Height91 Bound91 Limit91 Rad91 One91)
modules=(Grid92 Table92 ReachGrid92 ReachTable92 Residues92 Nine92 Reduce92 Solo92 Six92 Cert92 Strict92 Bridge92 Reach92 Rise92)
for n in "${prev90[@]}"; do cp "$stage/../stage90/$n.lean" .; done
for n in "${prev91[@]}"; do cp "$stage/../stage91/$n.lean" .; done
for n in "${modules[@]}"; do cp "$stage/$n.lean" .; done
build_module() {
  local name="$1"
  shift
  lean -j2 "$@" -o "$name.olean" "$name.lean" > "$name.log" 2>&1 || { cat "$name.log"; return 1; }
  if grep -Eq 'sorryAx|uses .sorry.|error:' "$name.log"; then cat "$name.log"; return 1; fi
  echo "Built $name"
}
build_tables() {
  build_module Grid92 -c Grid92.c
  build_module ReachGrid92 -c ReachGrid92.c
  leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o libGrid92.so Grid92.c
  leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o libReachGrid92.so ReachGrid92.c Grid92.c
  build_module Table92 --plugin=./libGrid92.so
  build_module ReachTable92 --plugin=./libReachGrid92.so
}
verify() {
  lean --version
  lean --version | grep -q 'version 4.24.0,'
  build_tables & tables=$!
  build_module GrowthForm90
  build_module GrowthSign90 & sig=$!
  build_module Band90 & band=$!
  build_module Nonzero90 & nz=$!
  build_module Balance90 & bal=$!
  build_module GrowthLocal90
  build_module GrowthJoin90
  wait "$sig"
  build_module Growth90
  wait "$bal"
  build_module General90
  wait "$band"
  build_module Height90
  wait "$nz"
  build_module Strip90
  build_module Product91
  build_module Even91 & even=$!
  build_module Pair91 & pair=$!
  build_module Wide91 & wide=$!
  build_module Convex91
  build_module Mass91
  build_module Tail91
  build_module Cross91
  build_module Cut91
  wait "$wide"; wait "$pair"; wait "$even"; wait "$tables"
  build_module Power91 & power=$!
  build_module Nine91 & nine=$!
  build_module WideCut91
  build_module Slope91
  build_module SixTotal91
  build_module Height91
  build_module Nine92 & localform=$!
  build_module Residues92 & residues=$!
  wait "$power"; wait "$nine"
  build_module Best91
  build_module Bound91 & bound=$!
  build_module Limit91
  build_module Rad91
  build_module One91
  build_module Solo92 & single=$!
  build_module Six92 & six=$!
  wait "$localform"; wait "$residues"; wait "$bound"
  build_module Reduce92
  build_module Cert92
  build_module Bridge92
  build_module Reach92
  wait "$six"; wait "$single"
  build_module Strict92
  build_module Rise92
  python3 -B - <<'PY'
import re, subprocess
from pathlib import Path
lines = ["import Rise92", "open Stage92"]
names = []
for p in sorted(Path('.').glob('*92.lean')):
    names += ['Stage92.'+n for n in re.findall(r'^(?:theorem|lemma)\s+([\w\x27.]+)',p.read_text(),re.M)]
lines += ['#print axioms '+n for n in names]
for a,b,thm in [(21,4,"strict92"), (100,19,"rise92")]:
    lines.append(f"""
example {{x y : ℕ}} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      {a}*(x+i).factorization p < {b}*(y+i).factorization p :=
  {thm} hx hxy hY hs
""")
Path("Audit.lean").write_text("\n".join(lines)+"\n")
p=subprocess.run(["lean","-j2","Audit.lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(p.stdout,end='')
p.check_returncode()
output=p.stdout.replace(" does not depend on any axioms"," depends on axioms: []")
report=re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",output)
if [n for n,_ in report]!=names or "sorryAx" in output:
    raise SystemExit("Missing or incomplete axiom report")
native={"Stage92."+n for n in "table92 reachCheck92 screen92 solo92 sixTotal92 strict92 rise92".split()}
for n,ax in report:
    extra={a.strip() for a in ax.split(',') if a.strip()}-{'Classical.choice','propext','Quot.sound'}
    if extra!=({'Lean.ofReduceBool','Lean.trustCompiler'} if n in native else set()):
        raise SystemExit("Unexpected axioms for "+n)
print(f"PASS. {len(list(Path('.').glob('*92.lean')))} new modules, {len(report)} public theorems, {len(native)} with compiler trust.")
PY
  for n in "${prev90[@]}"; do cmp "$stage/../stage90/$n.lean" "$n.lean"; done
  for n in "${prev91[@]}"; do cmp "$stage/../stage91/$n.lean" "$n.lean"; done
  for n in "${modules[@]}"; do cmp "$stage/$n.lean" "$n.lean"; done
}
verify 2>&1 | tee "$build/verification.log"
cp "$build/verification.log" "$stage/verification.log"
if [[ ${1:-} == --many ]]; then bash "$stage/verifyMany92.sh" --prebuilt; fi
