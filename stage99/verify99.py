#!/usr/bin/env python3
"""Build a closed graph of Stage 95–99 source files and audit Stage 99.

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
roots = ['Cross99','Window99','Controls99']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('99')):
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
        if not mod.endswith(('95','96','97','98','99')):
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
        if n.endswith('99'):
            names += ['Stage99.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (reducedStep96 x y m)^2 * span99 x y =
      edge96 x * adjacent98 x y * adjacent98 (x+1) (y+1) :=
  spanDet99 hx hxy hm

example {x y m p q a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (he : x+1=p^a*q^b) (hf : y+1=p^c*q^d)
    {S : Finset ℕ}
    (hz : ∀ z∈S, (reducedStep96 x y m)^2*z <
        edge96 x * adjacent98 x y * adjacent98 (x+1) (y+1) ∧ ∃ i j : ℕ, z=p^i*q^j)
    (hl : 2*area99 a b c d<S.card) :
    ∃ r : ℕ, r.Prime ∧ r∣tail95 x y 1 ∧ ¬r∣m*upperRad95 y :=
  centerEscape99 hx hxy hm ha hb hc he hf hz hl

example {x y m i k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2) (hk : 0<k)
    (h : 24*rowWidth99 x y i k ≤ (bits99 (window99 x y i) k)^2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  windowEscape99 hx hxy hm hi hk h

example {M X Y k : ℕ} (hm : 0<M) (hx : 1<X) (hy : 1<Y)
    (hi : ∀ s r : ℕ, 0<s → 0<r → X^s≠Y^r)
    (he : X^2 ≡ 1 [MOD M]) (hf : Y^2 ≡ 1 [MOD M])
    {S : Finset ℕ} (hs : X.primeFactors ⊆ S) (ht : Y.primeFactors ⊆ S)
    {w : ℕ → ℕ} (hk : 0<k) (hw : ∀ p∈S, p^k≤2^(w p)) :
    (bits99 M k)^2 < 24*width99 S w X Y :=
  spread99 hm hx hy hi he hf hs ht hk hw

example {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    ((∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) ∧ relation99 x y) ↔
      normal99 x y ∨ normal99 y x :=
  normalIff99 hx hxy

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hbad : (adjacent98 x y * adjacent98 (x+1) (y+1))%4≠3 ∨
      adjacent98 x y%4≠Nat.gcd (adjacent98 x y) (adjacent98 (x+1) (y+1))%4) :
    ¬relation99 x y :=
  detRankSix99 hx hxy hs hbad

example {G g A B : ℕ} (hg : 0<g) (ht : 2^g ≡ 1 [MOD G])
    (ha : orbit99 G g (A^2)) (hb : orbit99 G g B)
    {S : Finset ℕ} (hs : ∀ z∈S, z<G ∧ ∃ i j l : ℕ, z=2^i*(A^2)^j*B^l) :
    S.card ≤ g :=
  orbitBound99 hg ht ha hb hs

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : relation99 x y) :
    let t := reducedStep96 x y m
    ∃ X Y A B a b c d u v : ℕ, ((x=X ∧ y=Y) ∨ (x=Y ∧ y=X)) ∧
    1<A ∧ 1<B ∧ A%4=3 ∧ B%4=1 ∧ Nat.Coprime A B ∧
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 2≤u ∧ 2≤v ∧ Odd a ∧ Odd b ∧
    Nat.Coprime a b ∧ Nat.Coprime c d ∧ b*c<a*d ∧
    X=2*A^a ∧ Y=2^(u+1)*A^b ∧ X+2=2^(v+1)*B^c ∧ Y+2=2*B^d ∧
    A^a+1=2^v*B^c ∧ B^d=2^u*A^b+1 ∧ same98 (X+1) (Y+1) ∧
    adjacent98 x y=t*B^(min c d) ∧ adjacent98 (x+1) (y+1)=t*A^(min a b) ∧
    A^(min a b) ∣ 2^(v*d)-1 ∧ B^(min c d) ∣ 2^(u*a)-1 ∧
    (let G := Nat.gcd (X+1) (Y+1)
     let g := flipIndex99 a b c d u v
     8≤g ∧ 2^g ≡ 1 [MOD G] ∧ orbit99 G g (A^2) ∧ orbit99 G g B) :=
  reducedFive99 hx hxy hm hs hr

example {A B a b c d u v N : ℕ}
    (hA : 1<A) (hB : 1<B) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (h1 : A^(min a b) ∣ 2^(v*d)-1) (h2 : B^(min c d) ∣ 2^(u*a)-1)
    (h3 : v*d≤N) (h4 : u*a≤N) :
    b*c<a*d ∧ 4*(a*d)≤N^2 ∧ A<2^N ∧ B<2^N :=
  crossBounds99 hA hB ha hb hc hd hu hv he hf h1 h2 h3 h4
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
    print(f'PASS. {sum(n.endswith("99") for n in src)} new modules, {len(report)} public theorems, standard axioms only.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 99 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
