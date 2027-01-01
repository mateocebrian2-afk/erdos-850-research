#!/usr/bin/env bash
# Standalone Lean 4.24.0 verification of the congruence construction.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
{
  lean --version
  for mod in Barrier EvenWitness OddWitness AnyModulus; do
    cp "$stage/$mod.lean" .
    lean -j2 -o "$mod.olean" "$mod.lean"
  done
} 2>&1 | tee "$build/Barrier.log"
python3 -B - "$build/Barrier.log" <<'PY'
import re,sys
report=open(sys.argv[1]).read()
names=["chooseShift84","localWitness84","barrier84","evenWitness84","oddWitness84","arbitraryModulus84"]
entries=re.findall(r"'Stage84\.(\w+)' depends on axioms: \[([^\]]*)\]", report)
if [n for n,_ in entries]!=names:
    sys.exit("Missing axiom report")
for name,items in entries:
    if {a.strip() for a in items.split(",")} - {"propext","Classical.choice","Quot.sound"}:
        sys.exit(f"Nonstandard axiom in {name}")
print("PASS. Six standalone theorems with standard axioms only.")
PY
cp "$build/Barrier.log" "$stage/barrier-verification.log"
