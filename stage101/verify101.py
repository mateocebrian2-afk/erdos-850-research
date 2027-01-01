#!/usr/bin/env python3
"""Build a closed graph of Stage 95–101 source files and audit Stage 101.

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
roots = ['TwoModuli101','LongLift101']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('101')):
        return
    path = stage.parent / ('stage'+re.search(r'\d+$',name).group()) / (name+'.lean')
    s = path.read_text()
    if re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b', s):
        raise SystemExit('Unexpected declaration in '+name)
    src[name] = path
    deps[name] = set()
    for mod in re.findall(r'^import\s+(\w+)\b', s, re.M):
        if mod in ('Mathlib', 'Init'):
            continue
        if not mod.endswith(('95','96','97','98','99','100','101')):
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
        if n.endswith('101'):
            names += ['Stage101.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage100 Stage101']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {A B a b c d u v : ℕ} (hA : 1<A) (hB : 1<B)
    (hA4 : A%4=3) (hB4 : B%4=1) (hab : Nat.Coprime A B)
    (oa : Odd a) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) : a=1 :=
  forcedUnit101 hA hB hA4 hB4 hab oa ob hc hd hu hv hcd he hf

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100) : ¬ relation99 x y :=
  noRelation101 hx hxy hs hst hlm

example {x y a b c d e f a' b' c' d' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100)
    (h : sixProduct98 x y a b c d e f = sixProduct98 x y a' b' c' d' e' f') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' :=
  rankSix101 hx hxy hs hst hlm h

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hr : relation99 x y)
    (hst : stormerOdd100) (hlm : lmn100) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  escape101 hx hxy hm hr hst hlm

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100) :
    6 ≤ (x*(x+1)*(x+2)).primeFactors.card :=
  support101 hx hxy hs hst hlm

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100) : passes101 x y 0 ∨ passes101 x y 2 :=
  simultaneous101 hx hxy hs hst hlm

example {A B b c d u v n : ℕ} (hA : 1<A) (hB : 1<B)
    (oA : Odd A) (h4 : B%4=1) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^1+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hn : d<2^(n+1)) (hlo : 2^n≤d) (hn0 : 36≤n) :
    u≤2*n ∧ B<2^u ∧ b<2*n+2 ∧ 256*n^4≤u+v ∧
    2^(256*n^4) ∣ B^d+2^u-1 :=
  precision101 hA hB oA h4 ob hc hd hu hv he hf hn hlo hn0

example {A B b c d u v : ℕ} (hA : 1<A) (hB : 1<B)
    (oA : Odd A) (h4 : B%4=1) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^1+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hi : interpolation101) : d<2^36 ∧ u≤70 :=
  boundedUnit101 hA hB oA h4 ob hc hd hu hv he hf hi
''')
    (build/'Audit.lean').write_text('\n'.join(a)+'\n')
    output = run('lean','-j2','Audit.lean')
    if 'warning:' in output:
        raise RuntimeError(output)
    print(output,end='')
    normalized = output.replace(' does not depend on any axioms', ' depends on axioms: []')
    report = re.findall(r"'([\w'.]+)' depends on axioms: \[([^\]]*)\]",normalized)
    if [n for n,_ in report] != names:
        raise RuntimeError('Incomplete axiom report')
    for name, ax in report:
        extra = {a.strip() for a in ax.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
        if extra:
            raise RuntimeError('Unexpected axioms '+name)
    print(f'PASS. {sum(n.endswith("101") for n in src)} new modules, {len(report)} public theorems, standard axioms only.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 101 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
