#!/usr/bin/env python3
"""Build a closed graph of Stage 90–93 source files and audit Stage 93.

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
parser.add_argument('--core', action='store_true')
parser.add_argument('--through-boundary',action='store_true',
                    help='Stop after the equality restrictions, before Window93')
parser.add_argument('--audit-only',action='store_true',
                    help='Audit an existing build on LEAN_PATH without recompilation')
args = parser.parse_args()
roots = ['Square93']
if not args.core:
    roots.append('Boundary93' if args.through_boundary else 'Window93')
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('93')):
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
        if not mod.endswith(('90','91','92','93')):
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
    if n=='Grid92':
        extra = ['-c', 'Grid92.c']
    if n in ('Table92','Pair93','Max93') and not args.prebuilt:
        extra = ['--plugin=./libGrid92.so']
    run('lean','-j2',*extra,'-o',n+'.olean',n+'.lean')
    if n=='Grid92':
        run('leanc','-O3','-DLEAN_EXPORTING','-fPIC','-shared','-o','libGrid92.so','Grid92.c')
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('93'):
            names += ['Stage93.'+t for t in re.findall(r"^(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage93']
    a += ['#print axioms '+n for n in names]
    for num, den, op, name in [(16,3,'≤','rise93'), (90,17,'<','above90')]:
        a.append(f"""
example {{x y : ℕ}} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      {num}*(x+i).factorization p {op} {den}*(y+i).factorization p :=
  {name} hx hxy hY hs
""")
    a.append("""
example {x y : ℕ} (hx : 2^27 ≤ x+1) (hy : (x+1)^2 ≤ y+1)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p) :
    y+1 < 2^160 := height93 hx hy H
""")
    if not args.core:
        a.append("""
example {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p) :
    (Stage90.excess90 x y = 4 ∨ Stage90.excess90 x y = 5 ∨ Stage90.excess90 x y = 6) ∧
    x+1 < 1635876000 ∧ y+1 < 2676090287376000000 :=
  residual93 hx hxy hY hs H

example {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (ht : 1635876000 ≤ x+1 ∨ 2676090287376000000 ≤ y+1) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      16*(x+i).factorization p < 3*(y+i).factorization p :=
  outside93 hx hxy hY hs ht
""")
    if 'Window93' in roots:
        a.append("""
example {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hT : (x+1)^15 ≤ (y+1)^7)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      16*(x+i).factorization p < 3*(y+i).factorization p := window93 hx hxy hT hs
""")
    (build/'Audit.lean').write_text('\n'.join(a)+'\n')
    output = run('lean','-j2','Audit.lean')
    print(output,end='')
    report = re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",output)
    if [n for n,_ in report] != names:
        raise RuntimeError('Incomplete axiom report')
    native = 0
    for name, ax in report:
        extra = {a.strip() for a in ax.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
        if extra:
            if extra != {'Lean.ofReduceBool','Lean.trustCompiler'}:
                raise RuntimeError('Unexpected axioms '+name)
            native += 1
        if name in ('Stage93.height93','Stage93.large93','Stage93.local93') and extra:
            raise RuntimeError('Unexpected compiler trust '+name)
    print(f'PASS. {sum(n.endswith("93") for n in src)} new modules, {len(report)} public theorems, {native} with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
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
