#!/usr/bin/env python3
"""Build a closed graph of Stage 90–94 source files and audit Stage 94.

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
roots = ['Strict94', 'Drops94']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('94')):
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
        if not mod.endswith(('90','91','92','93','94')):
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
    if n in ('Grid92', 'Trial94'):
        extra = ['-c', n+'.c']
    if n in ('Table92','Pair93','Max93') and not args.prebuilt:
        extra = ['--plugin=./libGrid92.so']
    if n=='FastTable94':
        extra = ['--plugin=./libTrial94.so']
    run('lean','-j2',*extra,'-o',n+'.olean',n+'.lean')
    if n in ('Grid92','Trial94'):
        run('leanc','-O3','-DLEAN_EXPORTING','-fPIC','-shared','-o','lib'+n+'.so',n+'.c')
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('94'):
            names += ['Stage94.'+t for t in re.findall(r"^(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage94']
    a += ['#print axioms '+n for n in names]
    a.append("""
example {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ p.Prime ∧ q.Prime ∧
      p ∣ x+i ∧ q ∣ x+j ∧ 16*(x+i).factorization p < 3*(y+i).factorization p ∧
      10*(x+j).factorization q < 3*(y+j).factorization q :=
  simultaneous94 hx hxy hY hs

example {x y : ℕ} (hx : 320 ≤ x) (hxy : x < y)
    (hY : 320*(x+1)^5 ≤ (y+1)^3)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ p.Prime ∧ q.Prime ∧
      p ∣ x+i ∧ q ∣ x+j ∧ 3*(x+i).factorization p < (y+i).factorization p ∧
      3*(x+j).factorization q < (y+j).factorization q :=
  twoRises94 hx hxy hY hs

example {x y : ℕ} (hx : 320 ≤ x) (hxy : x<y)
    (hl : 320*(x+1)^5 ≤ (y+1)^3) (hu : y+1 ≤ (x+1)^2)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p q : ℕ, i≤2 ∧ p≠q ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+i ∧
      3*(x+i).factorization p < (y+i).factorization p ∧
      (y+i).factorization q < (x+i).factorization q :=
  mixed94 hx hxy hl hu hs

example {x y : ℕ} (hx : 0 < x) (hxy : x<y) (hy : y+1 ≤ (x+1)^2)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ p.Prime ∧ q.Prime ∧
      p ∣ x+i ∧ q ∣ x+j ∧ (y+i).factorization p < (x+i).factorization p ∧
      (y+j).factorization q < (x+j).factorization q :=
  twoDrops94 hx hxy hy hs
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
        if name.split('.')[1] not in {'tableFive94','four94','five94','fiveRise94','sixTable94',
                'six94','strict94','simultaneous94'} and extra:
            raise RuntimeError('Unexpected compiler trust '+name)
    print(f'PASS. {sum(n.endswith("94") for n in src)} new modules, {len(report)} public theorems, {native} with compiler trust.')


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
