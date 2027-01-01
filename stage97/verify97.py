#!/usr/bin/env python3
"""Build a closed graph of Stage 95–97 source files and audit Stage 97.

Run with Lean 4.24.0, Mathlib v4.24.0 on LEAN_PATH, and Python 3.10+.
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
roots = ['Uniform97','PairThird97','Example97']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('97')):
        return
    path = stage.parent / ('stage'+name[-2:]) / (name+'.lean')
    s = path.read_text()
    if re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b', s):
        raise SystemExit('Unexpected declaration in '+name)
    src[name] = path
    deps[name] = set()
    for mod in re.findall(r'^import\s+(\w+)\b', s, re.M):
        if mod in ('Mathlib', 'Init'):
            continue
        if not mod.endswith(('95','96','97')):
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
    output = run('lean','-j2','-o',n+'.olean',n+'.lean')
    if 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('97'):
            names += ['Stage97.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {y F t : ℕ}
    (cert : Forced97 y (upperRad95 y) 2 F) (reject : ¬upperTest97 y F t)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  uniformEscape97 cert reject hx hxy hm

example {x y m F : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (cert : Forced97 y (upperRad95 y) 2 F) (t : ℕ) :
    (∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y) ∨ remaining97 x y m F t :=
  target97 hx hxy hm cert t

example {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    (tail95 x y 1 * tail95 y x 1).Coprime (reducedStep96 x y m) :=
  commonCoprime97 hx hxy hm

example {x y m k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hk : k≤2) (hq : ∀ u : ℕ, u≤2 → u≠k → ¬oddChange97 x y u) :
    oneSpot97 y m (reducedStep96 x y m) k :=
  oneSpotNecessary97 hx hxy hm hs hk hq

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x)
    (h : ∀ i : ℕ, i≤2 → ∀ q : ℕ, 11≤q → active97 (x+i) (y+i) q →
      separated97 (x+i) (y+i) q) : ∃ p : ℕ, Escape96 x y p :=
  largeEscape97 hx hxy hr h

example {x : ℕ} (hx : 0<x) (hxy : x<5831)
    (hs : ∀ i : ℕ, i≤1 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣5831+i)) : False :=
  noPair5831 hx hxy hs

example {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (h0 : ¬oddChange97 x y 0) (h2 : ¬oddChange97 x y 2)
    (hi : i≤2) (h3 : 3∣x+i) (h4 : 4∣y+i)
    (hc : (x+i).factorization 3 ≠ (y+i).factorization 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%8=7 ∧ q%3=2 ∧
      (q%8=1 ∨ q%8=7) ∧ (x+1).factorization p=1 ∧ (y+1).factorization q=1 ∧
      2≤(y+1).factorization p ∧ (y+1).factorization p%2=0 ∧
      2≤(x+1).factorization q ∧ (x+1).factorization q%2=0 :=
  thirdBoth97 hx hxy hm hs h0 h2 hi h3 h4 hc
''')
    (build/'Audit.lean').write_text('\n'.join(a)+'\n')
    output = run('lean','-j2','Audit.lean')
    print(output,end='')
    normalized = output.replace(' does not depend on any axioms', ' depends on axioms: []')
    report = re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",normalized)
    if [n for n,_ in report] != names:
        raise RuntimeError('Incomplete axiom report')
    for name, ax in report:
        extra = {a.strip() for a in ax.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
        if extra:
            raise RuntimeError('Unexpected axioms '+name)
    print(f'PASS. {sum(n.endswith("97") for n in src)} new modules, {len(report)} public theorems, standard axioms only.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 97 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
