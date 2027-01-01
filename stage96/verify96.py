#!/usr/bin/env python3
"""Build a closed graph of Stage 95–96 source files and audit Stage 96.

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
roots = ['Target96','Index96','External96']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('96')):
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
        if not mod.endswith(('95','96')):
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
        if n.endswith('96'):
            names += ['Stage96.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    (∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬ p∣m*upperRad95 y) ∨ Remaining96 x y m :=
  target96 hx hxy hm

example {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) (ht : m%4=2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  twoModFour96 hx hxy hm ht

example {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y)
    (hu : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p≠2 → p∣y+i →
      2*(m.factorization p+1) ≤ (y+i).factorization p)
    (h : y+1 ≤ (x+1)^3 ∨ m≤x) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬ p∣m*upperRad95 y :=
  cubeMissing96 hx hxy hm hu (h.imp_right (fun ht => le_trans (Nat.div_le_self _ _) ht))

example {x y : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=upperRad95 y)
    (hu : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p≠2 → p∣y+i → p^2∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣upperRad95 y :=
  firstMissing96 hx hxy hm hu

example {x y m t d : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y)
    (hd : d∣210) (hk : testProduct96 x y m = t^2*d) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y ∧
      (p≤7 ∨ (tail95 x y 1).factorization p % 2 = 1) :=
  squareMissing96 hx hxy hm hd hk

example {x y m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    tail95 x y 1 * Nat.gcd (residual96 x y) m = residual96 x y :=
  multiplier96 hx hxy hm

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ 11≤p ∧ (((x+i)*(y+i)).factorization p)%2 = 1 :=
  localOdd96 hx hxy (fun i hi p hp => (hs i hi p hp).mpr) (fun i hi p hp _ => hs i hi p hp)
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
    print(f'PASS. {sum(n.endswith("96") for n in src)} new modules, {len(report)} public theorems, standard axioms only.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 96 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
