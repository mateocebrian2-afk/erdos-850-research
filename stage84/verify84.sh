#!/usr/bin/env bash
# Run in a Lean 4.24.0 / Mathlib v4.24.0 environment, for example
# lake env bash /path/to/stage84/verify84.sh /path/to/Residuo15_850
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
sources = {p.stem: p for folder in local for p in folder.glob("*.lean")}
new = {p.stem: p for p in stage.glob(f"*{number}.lean")}
expected = "Aux84 AuxData84 AuxEval84 Case1D11_84 Case1D1_84 Case1D35_84 Case1D385_84 Case1D55_84 Case1D5_84 Case1D77_84 Case1D7_84 Case5D11_84 Case5D1_84 Case5D35_84 Case5D385_84 Case5D55_84 Case5D5_84 Case5D77_84 Case5D7_84 Checked84 Close84 DataProof84 Divisors84 Engine84 Escape84 Exception84 FieldData84 Four84 FourFactor84 FourJacobi84 FourShift84 Local84 Main84 Nonzero84 Pass84 Primes84 Primitive84 Project84 Range84 Reach84 Sieve84 Transfer84"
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
for name in sorted(new.keys() - {"Range84"}):
    visit(name)
central = set(deps)
# Only this module requires the later estimates from stages 78 through 81.
visit("Range84")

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
print(f"Always rebuilt for the main results: {', '.join(sorted(central - new.keys()))}.",flush=True)
print(f"Earlier dependencies: {len(deps)-len(new)}, reused: {len(done)}. Fresh Stage {number} modules: {len(new)}.", flush=True)
# Only generated C from Lean is used for the native evaluations.
compiled = ["Index83", "Engine83", "FieldData83", "Sieve83",
            "Engine84", "FieldData84", "Sieve84"]
def compile_module(name):
    flags = []
    if name in compiled or name == "AuxData84":
        flags.extend(["-c", name+".c"])
    if name.startswith("Case") and name.endswith("_84"):
        flags.append("--plugin=./libSieve84.so")
    if name == "AuxEval84":
        flags.append("--plugin=./libAuxData84.so")
    result = subprocess.run([lean,"-j2",*flags,"-o",name+".olean",name+".lean"],
                            cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not result.returncode and name in ("Sieve84", "AuxData84"):
        files = compiled if name == "Sieve84" else [name]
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
        ready.sort(key=lambda n: (not n.startswith("Case"), "D1_" not in n, n))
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
        names.append(f"Stage{number}." + name)
if not names:
    sys.exit("No theorem declarations detected.")
audit.extend("#print axioms " + n for n in names)
(build / "Audit.lean").write_text("\n".join(audit)+"\n")
audit_run = subprocess.run([lean,"-j2","Audit.lean"],cwd=build,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(audit_run.stdout, end="")
report = audit_run.stdout.replace(" does not depend on any axioms", " depends on axioms: []")
audit_report = re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",report)
if audit_run.returncode or [n for n,_ in audit_report] != names:
    sys.exit("Missing theorem axiom report.")
allowed = {"propext","Classical.choice","Quot.sound"}
native = {"Stage84."+n for n in ("auxEval84", "noAux84", "checked84", "cubic84", "lower84",
          "family84", "count84", "inverseShift84", "inverse84", "noScoped84", "heights84")}
native.update(f"Stage84.empty{a}D{d}_84" for a in [1,5] for d in [1,5,7,11,35,55,77,385])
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
