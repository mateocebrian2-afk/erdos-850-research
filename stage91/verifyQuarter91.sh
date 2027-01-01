#!/usr/bin/env bash
# The default invocation first rebuilds all dependencies from the repository.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
if [[ ${1:-} != --prebuilt ]]; then
  exec bash "$stage/verify91.sh" --quarter
fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
modules=(Rad91 One91 Join91 TightCRT91 Last91 Quarter91)
for n in "${modules[@]}"; do cp "$stage/$n.lean" .; done
verify_quarter() {
  lean --version
  lean --version | grep -q 'version 4.24.0,'
  for n in "${modules[@]}"; do
    lean -j2 -o "$n.olean" "$n.lean" > "$n.log" 2>&1 || { cat "$n.log"; return 1; }
    if grep -Eq 'sorryAx|uses .sorry.|error:' "$n.log"; then cat "$n.log"; return 1; fi
    echo "Built $n"
  done
  python3 -B - <<'PY'
import re, subprocess
from pathlib import Path
lines = ["import Quarter91", "open Stage91"]
names = []
for p in sorted(Path('.').glob('*.lean')):
    for n in re.findall(r'^(?:theorem|lemma)\s+([\w\x27.]+)',p.read_text(),re.M):
        names.append('Stage91.'+n)
lines += ['#print axioms '+n for n in names]
lines.append("""
example {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      21*(x+i).factorization p ≤ 4*(y+i).factorization p :=
  quarter91 hx hxy hY hs
""")
Path("Audit.lean").write_text("\n".join(lines)+"\n")
p=subprocess.run(["lean","-j2","Audit.lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(p.stdout,end='')
p.check_returncode()
output=p.stdout.replace(" does not depend on any axioms"," depends on axioms: []")
report=re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",output)
if [n for n,_ in report]!=names or "sorryAx" in output:
    raise SystemExit("Missing or incomplete axiom report")
native={"Stage91."+n for n in "tightCRT91 tightRev91 rejectPairs91 last91 quarter91".split()}
for n,ax in report:
    extra={a.strip() for a in ax.split(',') if a.strip()}-{'Classical.choice','propext','Quot.sound'}
    if extra!=({'Lean.ofReduceBool','Lean.trustCompiler'} if n in native else set()):
        raise SystemExit("Unexpected axioms for "+n)
print(f"PASS. 6 extension modules, {len(report)} public theorems, {len(native)} with compiler trust.")
PY
  for n in "${modules[@]}"; do cmp "$stage/$n.lean" "$n.lean"; done
}
verify_quarter 2>&1 | tee "$build/quarter.log"
cp "$build/quarter.log" "$stage/quarter.log"
