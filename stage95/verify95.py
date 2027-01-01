#!/usr/bin/env python3
"""Build a closed graph of Stage 90–95 source files and audit Stage 95.

Run with Lean 4.24.0, leanc, Mathlib v4.24.0 on LEAN_PATH, and Python 3.10+.
The --prebuilt option requires earlier stages already compiled on LEAN_PATH.
"""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

stage = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--prebuilt', action='store_true')
parser.add_argument('--jobs', type=int, default=5)
parser.add_argument('--audit-only',action='store_true',
                    help='Audit an existing build on LEAN_PATH without recompilation')
args = parser.parse_args()
roots = ['RadicalTest95', 'Pairs95', 'Upper95', 'OneWay95']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('95') and name != 'Trial94'):
        return
    path = stage.parent / ('stage'+name[-2:]) / (name+'.lean')
    s = path.read_text()
    if re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe)\b', s):
        raise SystemExit('Unexpected declaration in '+name)
    src[name] = path
    deps[name] = set()
    for mod in re.findall(r'^import\s+(\w+)\b', s, re.M):
        if mod in ('Mathlib', 'Init'):
            continue
        if not mod.endswith(('90','91','92','93','94','95')):
            raise SystemExit('Unrecognized dependency '+mod)
        visit(mod)
        if mod in src:
            deps[name].add(mod)


for r in roots:
    visit(r)


def run(*cmd):
    p = sp.run(cmd, stdout=sp.PIPE, stderr=sp.STDOUT, text=True, cwd=build, env=env)
    if p.returncode or re.search(r'sorryAx|uses .sorry.|error:', p.stdout):
        raise RuntimeError(' '.join(cmd)+'\n'+p.stdout)
    return p.stdout


def compile_module(n):
    extra = []
    if n in ('Grid92', 'Trial94', 'Slide95'):
        extra = ['-c', n+'.c']
    if n in ('Table92','Pair93','Max93') and not args.prebuilt:
        extra = ['--plugin=./libGrid92.so']
    if n=='FinStep95':
        extra = ['--plugin=./libTrial94.so','--plugin=./libSlide95.so']
    if n=='FastTable94':
        extra = ['--plugin=./libTrial94.so']
    run('lean','-j2',*extra,'-o',n+'.olean',n+'.lean')
    if n in ('Grid92','Trial94','Slide95'):
        run('leanc','-O3','-DLEAN_EXPORTING','-fPIC','-shared','-o','lib'+n+'.so',n+'.c')
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('95'):
            names += ['Stage95.'+t for t in re.findall(r"^(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95']
    a += ['#print axioms '+n for n in names]
    a.append("""
example {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    tail95 x y 1 ^ 9 * block95 y * quiet95 x y ^ 4 ∣
      block95 x ^ 5 * tail95 x y 2 ^ 4 * tail95 y x 5 := by
  simpa only [pow_one] using denomQuiet95 hx hy 1 4

example {x y : ℕ} (hx : 0<x) (hxy : x<y) (k : ℕ) :
    block95 x ≤ 2*(y-x)*tail95 x y 1 ∧ tail95 x y 1 ≤
    block95 x / Nat.gcd (y-x) ((ratio95 x y * ratio95 y x)^k) :=
  sandwich95 hx hxy k

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ¬ (tail95 x y 1 ∣ y-x ∧ tail95 y x 1 ∣ (y-x)^4) :=
  incompatible95 hx hxy hs

example {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    (∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) ↔
    (tail95 x y 1 ∣ (y-x)^(Nat.log 2 (tail95 x y 1)) ∧
     tail95 y x 1 ∣ (y-x)^(Nat.log 2 (tail95 y x 1))) :=
  criterion95 hx hxy

example {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    (∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) ↔
    (upperRad95 y ∣ y-x ∧ tail95 x y 1 ∣ (y-x)^(Nat.log 2 (tail95 x y 1))) :=
  radicalTest95 hx hxy

example {x y i j : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hij : i<j) (hj : j≤2) :
    x < 2^27 * (charge95 (x+i) (y+i) * charge95 (x+j) (y+j))^8 := by
  have H := pairs95 hx hxy hs i (j-i) (by omega) (by omega)
  rwa [show x+i+(j-i)=x+j by omega, show y+i+(j-i)=y+j by omega] at H

example {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      (5*(x+i).factorization p < (y+i).factorization p ∨
       2*(y+i).factorization p < (x+i).factorization p) :=
  either95 hx hxy hs
""")
    (build/'Audit.lean').write_text('\n'.join(a)+'\n')
    output = run('lean','-j2','Audit.lean')
    print(output,end='')
    normalized = output.replace(' does not depend on any axioms', ' depends on axioms: []')
    report = re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",normalized)
    if [n for n,_ in report] != names:
        raise RuntimeError('Incomplete axiom report')
    native = 0
    for name, ax in report:
        extra = {a.strip() for a in ax.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
        if extra:
            if extra != {'Lean.ofReduceBool','Lean.trustCompiler'}:
                raise RuntimeError('Unexpected axioms '+name)
            native += 1
        if bool(extra) != (name.split('.')[1] in {'checkedStep95','belowFive95','either95','incompatible95'}):
            raise RuntimeError('Unexpected compiler trust '+name)
    print(f'PASS. {sum(n.endswith("95") for n in src)} new modules, {len(report)} public theorems, {native} with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 95 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
    if 'version 4.24.0,' not in version:
        raise SystemExit('Lean 4.24.0 required')
    for n,p in src.items():
        shutil.copyfile(p, build/p.name)
    if args.audit_only:
        print('Auditing previously compiled modules on LEAN_PATH')
    done, pending, jobs = set(), (set() if args.audit_only else set(src)), {}
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or jobs:
            for n in sorted(pending):
                if deps[n] <= done:
                    jobs[pool.submit(compile_module,n)] = n
                    pending.remove(n)
            if not jobs:
                raise RuntimeError('Dependency cycle')
            for j in cf.wait(jobs,return_when=cf.FIRST_COMPLETED).done:
                n = j.result()
                del jobs[j]
                done.add(n)
                print('Built',n,flush=True)
    for n,p in src.items():
        if p.read_bytes() != (build/p.name).read_bytes():
            raise RuntimeError('Source changed during build '+n)
    audit()
