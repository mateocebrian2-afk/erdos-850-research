#!/usr/bin/env bash
# Run in a Lean 4.24.0 / Mathlib v4.24.0 environment, for example
# lake env bash /path/to/stage75/verify75.sh /path/to/Residuo15_850
# Add --reuse to trust already compiled earlier stages from those sources.
# The default recompiles every non-Mathlib dependency in a new directory.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$stage"
python3 - "$build" "$@" <<'PY' 2>&1 | tee verification.log
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse, os, re, shutil, subprocess, sys

build = Path(sys.argv[1]).resolve()
parser = argparse.ArgumentParser()
parser.add_argument("archive", type=Path, help="directory containing Finitud850.lean")
parser.add_argument("--reuse", action="store_true", help="reuse available .olean dependencies")
args = parser.parse_args(sys.argv[2:])
archive, stage = args.archive.resolve(), Path.cwd()
if not (archive / "Finitud850.lean").is_file():
    sys.exit("Pass the unpacked Residuo15_850 source directory.")
lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if "version 4.24.0," not in version:
    sys.exit("Expected Lean 4.24.0.")
os.environ.pop("PYTHONOPTIMIZE", None)
data = subprocess.check_output([sys.executable, "make75.py"])
if data != (stage / "Data75.lean").read_bytes():
    sys.exit("Data75.lean differs from make75.py output.")
print("Independent exact arithmetic passed for 91 certificates. Data75.lean matches byte for byte.", flush=True)

for mode,filename in (("small","Small75.lean"),("large","Panels75.lean")):
    proof = subprocess.check_output([sys.executable,"-B","makePanels75.py",mode])
    if proof != (stage / filename).read_bytes():
        sys.exit(filename+" differs from regenerated output.")
    print(f"{filename} matched. {proof.count(b'by decide +kernel')} interval certificates.",flush=True)
subprocess.run([sys.executable,"-B","audit75.py"],check=True)

# The fresh directory comes first. No Stage 75 object is reused.
local = [archive] + [stage.parent / f"stage{i}" for i in (65,66,67,68,70,71,72,73,74)]
sources = {p.stem: p for folder in local for p in folder.glob("*.lean")}
new = {p.stem: p for p in stage.glob("*75.lean")}
expected = set("Adaptive75 Binary75 Cap75 Cert75 Choice75 Close75 Collision75 Data75 Exponent75 Frontier75 Gap75 Height75 Light75 Panels75 Plans75 Poly75 RationalPlan75 Result75 Sharp75 Sign75 Size75 Small75 Ternary75 Two75 TwoPlus75 Weighted75".split())
if expected - new.keys():
    sys.exit("Missing modules: " + ", ".join(sorted(expected - new.keys())))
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
                           if not x.startswith("Mathlib.") and x != "Init")
    deps[name] = imports
    for dep in imports:
        visit(dep)
for name in sorted(new):
    visit(name)
paths = [str(build)]
for path in os.environ.get("LEAN_PATH","").split(os.pathsep):
    if path and Path(path).resolve() not in [stage, *local]:
        paths.append(str(Path(path).resolve()))
os.environ["LEAN_PATH"] = os.pathsep.join(paths)
done = set()
if args.reuse:
    for name in sorted(deps.keys() - new.keys()):
        o = sources[name].with_suffix(".olean")
        if o.is_file():
            shutil.copyfile(o, build/o.name)
            done.add(name)
print(f"Earlier dependencies: {len(deps)-len(new)}, reused: {len(done)}. Fresh Stage 75 modules: {len(new)}.", flush=True)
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
            if code or "sorryAx" in output or "error:" in output:
                sys.exit(name + " failed\n" + output)
            print("Built " + name, flush=True)
            done.add(name)

# Audit every theorem declared in these modules in a separate Lean process.
names = []
audit = ["import " + n for n in sorted(new)]
for module in sorted(new):
    text = (build/(module+".lean")).read_text()
    for name in re.findall(r"^theorem\s+([\w'.]+)", text, re.MULTILINE):
        names.append(name if "." in name else "Stage75." + name)
audit.extend("#print axioms " + n for n in names)
(build / "Audit75.lean").write_text("\n".join(audit)+"\n")
audit_run = subprocess.run([lean,"-j2","Audit75.lean"],cwd=build,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(audit_run.stdout, end="")
audit_run.stdout = audit_run.stdout.replace(" does not depend on any axioms", " depends on axioms: []")
audit_report = re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",audit_run.stdout)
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
print(f"PASS. {len(new)} new Lean modules, {len(names)} theorem axiom reports, standard axioms only.")
PY
