"""Audit the optional extension after Close83 has been built."""
from pathlib import Path
import os, re, subprocess, sys
stage = Path(__file__).resolve().parent
build = Path(sys.argv[1]).resolve()
if not (build / "Close83.olean").is_file():
    sys.exit("Pass a build directory containing Close83.olean.")
env = os.environ.copy()
paths = [Path(p).resolve() for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [build]+paths if p != stage or stage==build)
source = stage / "Positive.lean"
run = subprocess.run(["lean","-j2",source.name],cwd=stage,env=env,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(run.stdout,end="")
if run.returncode or "sorryAx" in run.stdout or "uses `sorry`" in run.stdout:
    sys.exit("Positive.lean failed")
base = {"propext", "Classical.choice", "Quot.sound"}
expected = {"Stage83.noPositiveOfCheck83": base,
            "Stage83.noPositive83": base | {"Lean.ofReduceBool", "Lean.trustCompiler"}}
report = re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",run.stdout)
if {name:{a.strip() for a in ax.split(",")} for name,ax in report} != expected:
    sys.exit("Unexpected axiom report for Positive.lean")
print("PASS. Both additional theorems for arbitrary positive d and t.")
