#!/usr/bin/env bash
# Run in a Lean 4.24.0 / Mathlib v4.24.0 environment, for example
# lake env bash /path/to/stage90/verify90.sh /path/to/Residuo15_850
# --reuse trusts existing earlier-stage objects. By default, every
# non-Mathlib dependency is rebuilt from source in a fresh directory.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
verify_stage() {
python3 -B - "$build" "$stage" "$@" <<'PY'
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse, os, re, shutil, subprocess, sys

build, stage = (Path(arg).resolve() for arg in sys.argv[1:3])
number = int(stage.name[5:])
parser = argparse.ArgumentParser()
parser.add_argument("archive", type=Path, help="directory containing Finitud850.lean")
parser.add_argument("--reuse", action="store_true", help="reuse available .olean dependencies")
args = parser.parse_args(sys.argv[3:])
archive = args.archive.resolve()
if not (archive / "Finitud850.lean").is_file():
    sys.exit("Pass the unpacked Residuo15_850 source directory.")
lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if "version 4.24.0," not in version:
    sys.exit("Expected Lean 4.24.0.")

# Resolve local imports, including those in the unpacked stage 29 archive.
local = [archive, stage.parent / "stage63"] + [stage.parent / f"stage{i}" for i in range(65,number)]
for num in range(38,42):
    label = f"2026-12-31-stage{num}"
    options = [stage.parent / "research-snapshots" / label, stage.parent / label, stage.parent / f"stage{num}"]
    local.append(next((folder for folder in options if folder.is_dir()), options[0]))
sources = {p.stem: p for folder in local for p in folder.glob("*.lean")}
new = {p.stem: p for p in stage.glob(f"*{number}.lean")}
expected = "Balance90 Box90 Close90 General90 Growth90 GrowthForm90 GrowthJoin90 GrowthLocal90 GrowthSign90 Large90 Pairs90 Prime90 Project90 SmBudget90 SmCeil90 SmCore90 SmCut90 SmEstimate90 SmPlans90 SmRatio90 SmRect90 SmRoot90 SmScalar90 SmSlots90 SmTen90 Wheel90"
# The four additional band modules are checked by verifyBand90.sh.
new = {k:v for k,v in new.items() if k in expected.split()}
missing = set(expected.split()) - new.keys()
if missing:
    sys.exit("Missing modules: " + ", ".join(sorted(missing)))
sources.update(new)
deps = {}
def visit(name):
    if name in deps:
        return
    if name not in sources:
        sys.exit(f"Missing dependency {name}.lean")
    src = sources[name]
    shutil.copyfile(src, build / src.name)
    imports = []
    for line in src.read_text().splitlines():
        if line.startswith("import "):
            imports.extend(x for x in line.split("--")[0].split()[1:]
                           if not x.startswith("Mathlib.") and x not in ("Mathlib", "Init", "Std"))
    deps[name] = imports
    for dep in imports:
        visit(dep)
for name in sorted(new):
    visit(name)
central={"Bounds23","Parametros23","Index83","Engine83","FieldData83","Sieve83","Engine84","FieldData84","Sieve84","AuxData84"} & deps.keys()
# Rebuild the interpolation, the sieve and their direct inputs.
central.update(n for n in deps if n in {"Direct86","Inversa19","Binaria20","Lower87","Close87","Cubic87","Medium87","Exclusion87","Pairs87"})
if not args.reuse:
    central.update(deps)
# Current-stage .olean files are never reused.
paths = [str(build)]
for path in os.environ.get("LEAN_PATH","").split(os.pathsep):
    if path and Path(path).resolve() not in [stage, *local]:
        paths.append(str(Path(path).resolve()))
os.environ["LEAN_PATH"] = os.pathsep.join(paths)
done = set()
if args.reuse:
    for name in sorted(deps.keys() - new.keys()):
        obj = sources[name].with_suffix(".olean")
        if obj.is_file() and name not in central:
            shutil.copyfile(obj, build / obj.name)
            done.add(name)
print(f"Always rebuilt earlier modules: {', '.join(sorted(central - new.keys()))}.",flush=True)
print(f"Earlier dependencies: {len(deps)-len(new)}, reused: {len(done)}. Fresh Stage {number} modules: {len(new)}.", flush=True)
# Only generated C from Lean is used for the native evaluations.
compiled = ["Index83", "Engine83", "FieldData83", "Sieve83",
            "Engine84", "FieldData84", "Sieve84"]
extra88 = ["Engine83","Index83","Engine84","FieldData88","Engine88","Sieve88"]
def compile_module(name):
    flags = []
    if name in compiled or name in extra88 or name in ("AuxData84","Wheel90"):
        flags.extend(["-c", name+".c"])
    if name == "Prime90":
        flags.append("--plugin=./libWheel90.so")
    if name.startswith("Case") and name.endswith("_84"):
        flags.append("--plugin=./libSieve84.so")
    if name.startswith("Block") and name.endswith("_88"):
        flags.append("--plugin=./libSieve88.so")
    if name == "AuxEval84":
        flags.append("--plugin=./libAuxData84.so")
    result = subprocess.run([lean,"-j2",*flags,"-o",name+".olean",name+".lean"],
                            cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not result.returncode and name in ("Sieve84", "AuxData84", "Sieve88", "Wheel90"):
        files = compiled if name == "Sieve84" else extra88 if name == "Sieve88" else ["Engine83","Wheel90"] if name=="Wheel90" else [name]
        subprocess.run([lean.parent/"leanc", "-DLEAN_EXPORTING", "-O3", "-shared", "-fPIC",
                        *[m+".c" for m in files], "-o", "lib"+name+".so"], cwd=build, check=True)
    return name, result.returncode, result.stdout
# Wait for transitive imports as well. A reused object may depend on
# an earlier module that the main theorem is rebuilding from source.
def ancestors(name):
    result = set()
    todo = list(deps[name])
    while todo:
        n = todo.pop()
        if n not in result:
            result.add(n)
            todo.extend(deps[n])
    return result
requires = {n: ancestors(n) for n in deps}
workers = int(os.environ.get("JOBS","2"))
with ThreadPoolExecutor(max_workers=workers) as pool:
    running = {}
    while len(done) < len(deps):
        ready = sorted(n for n,ds in requires.items() if n not in done and n not in running and ds <= done)
        ready.sort(key=lambda n: (not n.startswith(("Case","Block")), "D1_" not in n, n))
        for name in ready[:workers-len(running)]:
            running[name] = pool.submit(compile_module, name)
        if not running:
            sys.exit("Cyclic dependencies.")
        finished, _ = wait(running.values(), return_when=FIRST_COMPLETED)
        for future in finished:
            name, code, output = future.result()
            del running[name]
            if code or "sorryAx" in output or "error:" in output or "uses `sorry`" in output:
                sys.exit(name + " failed\n" + output)
            print("Built " + name, flush=True)
            done.add(name)

# Audit public theorems separately against the freshly generated objects.
names = []
audit = ["import " + n for n in sorted(new)]
for module in sorted(new):
    text = (build/(module+".lean")).read_text()
    for name in re.findall(r"^(?:theorem|lemma)\s+([\w'.]+)", text, re.MULTILINE):
        names.append(f"Stage{number}." + ("Balance." if name in {"sixPowerObstruction","tripleGap"} else "") + name)
if not names:
    sys.exit("No theorem declarations detected.")
audit.extend("#print axioms " + n for n in names)
audit.append("""
open Real Cubic850 Stage90
example {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, Nat.Prime p → (p ∣ x+i ↔ p ∣ y+i))
    (hrange : (y-x)^2 ≤ 5*x*y ∨
      (15147000 ≤ x+1 ∧ (x+1)^2 ≤ y+1)) :
    ∃ i : ℕ, i ≤ 2 ∧ ∃ p : ℕ, Nat.Prime p ∧ (p^6 ∣ x+i ∨ p^6 ∣ y+i) :=
  sixthPower90 hx hxy H hrange
example {x y e : ℕ} (hx : 0 < x) (hxy : (x+1)^2 ≤ y+1) (he : 0 < e)
    (H : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^5) :
    y+1 < 15147000*(x+1)*e^3 :=
  growth90 hx hxy he H

example {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hshift : 2*u < t) :
    9 ≤ u ∧ b < d ∧ b ≤ 498 ∧ u ≤ 1084 ∧ (b*u < 6508 ∨ (b ≤ 132 ∧ u ≤ 75)) ∧
    (b,u) ∈ pairs90 ∧ log d < 53 ∧ d < 104200000000000000000000 :=
  finite90 hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho h3 hx hy hshift
example {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b < d) (hu : 9 ≤ u) :
    b ≤ 498 ∧ u ≤ 1084 ∧ (b*u < 6508 ∨ (b ≤ 132 ∧ u ≤ 75)) ∧
    log d < 53 ∧ d < 104200000000000000000000 :=
  box90 H hbd hu
example {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b < d) (hu : 3 < u) (h3 : 3 ∣ u) :
    (b,u) ∈ pairs90 ∧ d < 104200000000000000000000 :=
  projection90 H hbd hu h3
example : pairs90.length = 844 ∧ pairs90.Nodup := ⟨count90, distinct90⟩
""")
# Recompute the CSV. Check the exact sequence of widths in Lean.
import csv
rows = (stage / "pairs90.csv").read_bytes()
if subprocess.check_output([sys.executable, "-B", stage / "enumerate90.py"]) != rows:
    sys.exit("Independent CSV mismatch.")
reader = csv.reader(rows.decode().splitlines())
if next(reader) != ["b","u"]:
    sys.exit("Unexpected CSV header.")
pairs = [(int(b),int(u)) for b,u in reader]
widths = [sum(u==6*i+9 for _,u in pairs) for i in range(180)]
if pairs != [(6*(j+1),6*i+9) for i,m in enumerate(widths) for j in range(m)]:
    sys.exit("Unexpected CSV ordering.")
audit.append("set_option maxHeartbeats 6000000")
audit.append("set_option maxRecDepth 16384")
audit.append("example : (List.range 180).map (fun i => (group90 i).length) = " +
             repr(widths) + " := by decide +kernel")
print("Verifying all 844 CSV pairs by ordered groups in Lean.", flush=True)
(build / "Audit.lean").write_text("\n".join(audit)+"\n")
audit_run = subprocess.run([lean,"-j2","Audit.lean"],cwd=build,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(audit_run.stdout, end="")
report = audit_run.stdout.replace(" does not depend on any axioms", " depends on axioms: []")
audit_report = re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",report)
if audit_run.returncode or "sorryAx" in report or [n for n,_ in audit_report] != names:
    sys.exit("Missing theorem axiom report.")
allowed = {"propext","Classical.choice","Quot.sound"}
native = {"Stage90."+n for n in "Balance.sixPowerObstruction Balance.tripleGap multiplicityFive90 twoRegions90 sixthPower90 box90 finite90 projection90 cube17_90 floor17_90 logFloor17_90 smCeil90 smCore90 smSecond90 smCut90 smRatio90 smFirst90".split()}
if not native <= set(names):
    sys.exit("Missing native theorem.")
for name, axioms in audit_report:
    extra = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
    expected_extra = {"Lean.ofReduceBool", "Lean.trustCompiler"} if name in native else set()
    if extra != expected_extra:
        sys.exit(f"Unexpected axioms for {name}: {extra}")
for module, src in new.items():
    if src.read_bytes() != (build / src.name).read_bytes():
        sys.exit(f"{src.name} changed during verification.")
print(f"PASS. {len(new)} new Lean modules, {len(names)} public theorem axiom reports, {len(native)} with native_decide, all others standard axioms only.")
PY
}
verify_stage "$@" 2>&1 | tee "$build/verification.log"
cp "$build/verification.log" "$stage/verification.log"
