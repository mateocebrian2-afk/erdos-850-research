#!/usr/bin/env bash
# Run in a Lean 4.24.0 / Mathlib v4.24.0 environment, for example
# lake env bash /path/to/stage80/verify80.sh /path/to/Residuo15_850
# --reuse trusts existing earlier-stage objects. By default, every
# non-Mathlib dependency is rebuilt from source in a fresh directory.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
verify_stage() {
python3 -B - "$build" "$stage" "$@" <<'PY'
from concurrent.futures import ThreadPoolExecutor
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
def check_source(script, args, module):
    output = subprocess.check_output([sys.executable, "-B", str(stage/script), *args], cwd=stage)
    if output != (stage/module).read_bytes():
        sys.exit(f"Generator mismatch: {module}")
    print(f"Reproduced {module} byte for byte.", flush=True)

check_source("makePlans80.py", [], "Plans80.lean")
check_source("makeFine80.py", [], "FinePlans80.lean")
check_source("screen80.py", ["--pairs"], "pairs80.csv")
check_source("screen80.py", ["--triples"], "triples80.csv")
subprocess.run([sys.executable, "-B", str(stage/"screen80.py")], cwd=stage, check=True)

expected = "Binary80 Bounds80 Candidates80 Caps80 Close80 Cost80 Dominant80 Energy80 FinePlans80 Finer80 Infinite80 Local80 Newton80 Obstruction80 Outer80 Pair80 PairDef80 Plan80 Plans80 Range80 Ratio80 Root80 Shift80 Split80 Techo80 Transfer80 Triples80 Weights80"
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
                           if not x.startswith("Mathlib.") and x not in ("Mathlib", "Init"))
    deps[name] = imports
    for dep in imports:
        visit(dep)
for name in sorted(new):
    visit(name)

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
        if obj.is_file():
            shutil.copyfile(obj, build / obj.name)
            done.add(name)
print(f"Earlier dependencies: {len(deps)-len(new)}, reused: {len(done)}. Fresh Stage {number} modules: {len(new)}.", flush=True)
def compile_module(name):
    result = subprocess.run([lean,"-j2","-o",name+".olean",name+".lean"],
                            cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return name, result.returncode, result.stdout
with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS","2"))) as pool:
    while len(done) < len(deps):
        ready = sorted(n for n,ds in deps.items() if n not in done and set(ds) <= done)
        if not ready:
            sys.exit("Cyclic dependencies.")
        for name, code, output in pool.map(compile_module, ready):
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
for name, axioms in audit_report:
    extra = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
    if extra:
        sys.exit(f"Unexpected axioms for {name}: {extra}")
for module, src in new.items():
    if src.read_bytes() != (build / src.name).read_bytes():
        sys.exit(f"{src.name} changed during verification.")
print(f"PASS. {len(new)} new Lean modules, {len(names)} public theorem axiom reports, standard axioms only.")
PY
}
verify_stage "$@" 2>&1 | tee "$stage/verification.log"
