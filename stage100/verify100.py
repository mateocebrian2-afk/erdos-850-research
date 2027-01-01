#!/usr/bin/env python3
"""Build a closed graph of Stage 95–100 source files and audit Stage 100.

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
roots = ['Main100']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('100')):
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
        if not mod.endswith(('95','96','97','98','99','100')):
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
        if n.endswith('100'):
            names += ['Stage100.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage100']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i k : ℕ} (hi : i≤2) (hk : 0<k) :
    (bits99 (window99 x y i) k)^2 ≤ 2*step100 i*rowWidth99 x y i k :=
  windowBound100 hx hxy hs hi hk

example {x y m i k s r : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2) (hk : 0<k)
    (h : 2*step100 i*powerCap100 x y i k s r < s*r*(bits99 (window99 x y i) k)^2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  powerEscape100 hx hxy hm hi hk h

example {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (oa : Odd a) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    ∀ r : ℕ, 0<r →
      (A ∣ 2^(v*r)-1 ↔ d ∣ r) ∧ (B ∣ 2^(u*r)-1 ↔ a ∣ r) ∧
      (A^(min a b) ∣ 2^(v*r)-1 ↔ d ∣ r) ∧ (B^(min c d) ∣ 2^(u*r)-1 ↔ a ∣ r) :=
  exactPeriods100 hA hB oA h4 oa ob hc hd hab hcd he hf

example {A B a b c u v : ℕ} (hA : 1<A) (hB : 1<B)
    (hA4 : A%4=3) (hB4 : B%4=1) (hab : Nat.Coprime A B)
    (ha : Odd a) (hb : Odd b) (hc : 0<c) (hu : 2≤u) (hv : 2≤v)
    (he : A^a+1=2^v*B^c) (hf : B=2^u*A^b+1) : False :=
  noOne100 hA hB hA4 hB4 hab ha hb hc hu hv he hf

example {A B b c d u v : ℕ} (hs : stormerOdd100) (hl : lmn100)
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (ob : Odd b) (hc : 0<c) (hd : 0<d) (hu : 2≤u) (hv : 2≤v)
    (hcd : Nat.Coprime c d)
    (he : A^1+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hg : 8≤flipIndex99 1 b c d u v) : False :=
  noUnitLeft100 hs hl hA hB oA h4 ob hc hd hu hv hcd he hf hg

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : relation99 x y) : endpoint100 x y :=
  endpointRank100 hx hxy hm hs hr

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hr : relation99 x y) (hn : ¬endpoint100 x y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  endpointEscape100 hx hxy hm hr hn

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : relation99 x y)
    (hst : stormerOdd100) (hlm : lmn100) (hsq : squarePlus100)
    (hri : ribet100) (hmf : minusFermat100) :
    ∃ X Y A B a b c d u v : ℕ, ((x=X ∧ y=Y) ∨ (x=Y ∧ y=X)) ∧
    1<A ∧ 1<B ∧ A%4=3 ∧ B%4=1 ∧ Nat.Coprime A B ∧
    3≤a ∧ 0<b ∧ 0<c ∧ 3≤d ∧ 2≤u ∧ 2≤v ∧ Odd a ∧ Odd b ∧ Odd c ∧
    X=2*A^a ∧ Y=2^(u+1)*A^b ∧ X+2=2^(v+1)*B^c ∧ Y+2=2*B^d ∧
    A^a+1=2^v*B^c ∧ B^d=2^u*A^b+1 ∧ same98 (X+1) (Y+1) ∧
    Nat.Coprime (a*d) (b*c) ∧ 2*a ∣ B.totient ∧ d ∣ A.totient ∧
    b*c+max (min a b) (min c d)<a*d ∧ 2^v<A ∧ min a b+1<d ∧
    9≤flipIndex99 a b c d u v ∧ Odd (flipIndex99 a b c d u v) ∧
    (∀ r : ℕ, 0<r → (A∣2^(v*r)-1 ↔ d∣r) ∧ (B∣2^(u*r)-1 ↔ a∣r)) ∧
    ((b<a ∧ d<c ∧ b+1<d ∧ (Odd d → d+1<a) ∧ (Even d → b=1)) ∨
     (a<b ∧ c<d ∧ a+1<d ∧ c+1<a ∧ Odd d)) :=
  remaining100 hx hxy hm hs hr hst hlm hsq hri hmf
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
    print(f'PASS. {sum(n.endswith("100") for n in src)} new modules, {len(report)} public theorems, standard axioms only.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 100 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
