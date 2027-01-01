#!/usr/bin/env bash
# The default invocation first rebuilds the dependencies from sources.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
if [[ ${1:-} != --prebuilt ]]; then
  exec bash "$stage/verify92.sh" --many
fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
verify_many() {
  lean --version
  lean --version | grep -q 'version 4.24.0,'
  for n in Barrier92 Count92 Many92 Integer92 Gap92 UniformGap92 Center92 Cubic92 Uniform92 Jump92 Transition92; do
    cp "$stage/$n.lean" .
    lean -j2 -o "$n.olean" "$n.lean" > "$n.log" 2>&1 || { cat "$n.log"; return 1; }
    if grep -Eq 'sorryAx|uses .sorry.|error:' "$n.log"; then cat "$n.log"; return 1; fi
    echo "Built $n"
  done
  python3 -B - <<'PY'
import re, subprocess
from pathlib import Path
lines = ["import Many92", "import Jump92", "import Transition92", "open Stage92"]
names = []
for p in sorted(Path('.').glob('*92.lean')):
    names += ['Stage92.'+n for n in re.findall(r'^(?:theorem|lemma)\s+([\w\x27.]+)',p.read_text(),re.M)]
lines += ['#print axioms '+n for n in names]
lines.append("""
example {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hcount : 28 ≤ (y*(y+1)*(y+2)).primeFactors.card) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      90*(x+i).factorization p ≤ 17*(y+i).factorization p :=
  many92 hx hxy hY hs hcount

example {x y : ℕ} (hx : 4 ≤ x+1) (hxy : x < y)
    (hz : (x+1)^27 ≤ (y+1)^10) (ht : 2^72 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      90*(x+i).factorization p < 17*(y+i).factorization p :=
  transition92 hx hxy hz ht hs

example {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : (x+1)^3 ≤ y+1)
    (ht : 2^81 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      72*(x+i).factorization p < 13*(y+i).factorization p :=
  jump92 hx hxy hy ht hs
""")
Path("Audit.lean").write_text("\n".join(lines)+"\n")
p=subprocess.run(["lean","-j2","Audit.lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(p.stdout,end='')
p.check_returncode()
report=re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",p.stdout)
if [n for n,_ in report]!=names or "sorryAx" in p.stdout:
    raise SystemExit("Missing or incomplete axiom report")
for n,ax in report:
    extra={a.strip() for a in ax.split(',') if a.strip()}-{'Classical.choice','propext','Quot.sound'}
    if extra:
        raise SystemExit("Unexpected axioms for "+n)
print(f"PASS. {len(list(Path('.').glob('*92.lean')))} additional modules, {len(report)} public theorems, standard axioms only.")
PY
  for n in Barrier92 Count92 Many92 Integer92 Gap92 UniformGap92 Center92 Cubic92 Uniform92 Jump92 Transition92; do cmp "$stage/$n.lean" "$n.lean"; done
}
verify_many 2>&1 | tee "$build/many.log"
cp "$build/many.log" "$stage/many.log"
