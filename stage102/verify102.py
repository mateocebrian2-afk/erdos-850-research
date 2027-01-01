#!/usr/bin/env python3
"""Build a closed graph of Stage 95–102 source files and audit Stage 102.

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
roots = ['Generator102','Right102']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('102')):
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
        if not mod.endswith(('95','96','97','98','99','100','101','102')):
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
        if n.endswith('102'):
            names += ['Stage102.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage100 Stage101 Stage102']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i k : ℕ} (hi : i≤2) (hk : 0<k) :
    (bits99 (window99 x y i) k)^2 ≤ 4*rowWidth99 x y i k :=
  windowBound102 hx hxy hs hi hk

example {x y m i k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2) (hk : 0<k)
    (h : 4*rowWidth99 x y i k < (bits99 (window99 x y i) k)^2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  windowEscape102 hx hxy hm hi hk h

example {x y k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hk : 0<k) :
    (bits99 ((x+1).gcd (y+1)) k)^2 ≤ 2*rowWidth99 x y 2 k :=
  rightBound102 hx hxy hs hk

example {x y m k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hk : 0<k)
    (h : 2*rowWidth99 x y 2 k < (bits99 ((x+1).gcd (y+1)) k)^2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  rightEscape102 hx hxy hm hk h

example {P Q X Y M a b c d : ℕ} (ha : 0<a) (hb : 0<b)
    (hc : Nat.Coprime a b) (hx : X=P^a*Q^b) (hy : Y=P^c*Q^d)
    (hm : X ≡ Y [MOD M]) (hs : X^2 ≡ 1 [MOD M]) :
    ∃ u v G : ℕ, a*u=b*v+1 ∧ G=P^v*Q^u ∧ P*G^b=X^u ∧ G^a=X^v*Q ∧
      M.Coprime G ∧ G^diffFlip99 (a*d) (b*c) ≡
        (if Even c ∧ Even d then X else 1) [MOD M] :=
  generator102 ha hb hc hx hy hm hs

example {x y P Q a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h6 : (x*(x+1)*(x+2)).primeFactors.card≤6)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : x+1=P^a*Q^b) (hf : y+1=P^c*Q^d)
    (ec : Even c) (ed : Even d) :
    ∀ p : ℕ, p.Prime → p≠2 → p∣x+2 →
      2^((diffFlip99 (a*d) (b*c)).factorization 2+1) ∣ p-1 :=
  matchSquareOrder102 hx hxy hs h6 ha hb hc he hf ec ed

example {x y Z W k l : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hk : 1<k) (hl : 1<l)
    (hZ : x+1=Z^k) (hW : y+1=W^l) :
    5≤(x*(x+2)).primeFactors.card :=
  endpointsFive102 hx hxy hs hk hl hZ hW

example {x y Z W k l : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hk : 1<k) (hl : 1<l)
    (hZ : x+1=Z^k) (hW : y+1=W^l) :
    7≤(x*(x+1)*(x+2)).primeFactors.card :=
  powersSeven102 hx hxy hs hk hl hZ hW

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h6 : (x*(x+1)*(x+2)).primeFactors.card≤6) :
    ¬properPower102 (x+1) ∨ ¬properPower102 (y+1) :=
  primitiveCenter102 hx hxy hs h6

example {x y P Q a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h6 : (x*(x+1)*(x+2)).primeFactors.card≤6)
    (ha : 0<a) (hc : 0<c) (he : x+1=P^a*Q^b) (hf : y+1=P^c*Q^d) :
    Nat.Coprime a b ∨ Nat.Coprime c d :=
  coprimeRow102 hx hxy hs h6 ha hc he hf

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : ¬relation99 x y)
    (h6 : (x*(x+1)*(x+2)).primeFactors.card=6) :
    ∃ p q a b c d : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      x+1=p^a*q^b ∧ y+1=p^c*q^d ∧ a*d≠c*b ∧ (Nat.Coprime a b ∨ Nat.Coprime c d) :=
  minimalCenter102 hx hxy hs hi h6

example {N W k m : ℕ} (hm : 1<m) (hk : 1<k) (hw : 1<W)
    (ho : ¬2∣W) (hW : W+1=2^m) (he : N^m=W^k+1) : False :=
  mersenneMixed102 hm hk hw ho hW he

example {x y P Q a b c d i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ t : ℕ, t≤2 → Stage98.same98 (x+t) (y+t))
    (hX : x+1=2^i*3^j) (hY : x+1∣y+1)
    (hp : 1<P) (hPQ : P<Q) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (he : x+2=P^a*Q^b) (hf : y+2=P^c*Q^d) :
    P<area99 a b c d ∧ x+1<(area99 a b c d)^3 :=
  smoothRight102 hx hxy hs hX hY hp hPQ ha hb hc he hf

example {x y C a b c d p q e f g h : ℕ} (hx : Odd x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hC : C.Prime) (oC : Odd C)
    (ha : 0<a) (hc : 0<c)
    (he : x+1=2^a*C^b) (hf : y+1=2^c*C^d)
    (hD : Odd (diffFlip99 (a*d) (c*b)))
    (hp : p.Prime) (hq : q.Prime) (hpe : 0<e) (hqf : 0<f)
    (hg : x+2=p^e*q^f) (hh : y+2=p^g*q^h)
    (hE : Odd (diffFlip99 (e*h) (g*f))) :
    (x%8=1 ∧ y%8=1 ∧ a=1 ∧ c=1 ∧ C%12=1 ∧ 3∣x+2 ∧ b<d ∧ x+1∣y+1) ∨
    (x%8=7 ∧ y%8=7 ∧ 3≤a ∧ 3≤c ∧ C=3 ∧ p%8=1 ∧ q%8=1) :=
  paritySplit102 hx hxy hs hC oC ha hc he hf hD hp hq hpe hqf hg hh hE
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
    print(f'PASS. {sum(n.endswith("102") for n in src)} new modules, {len(report)} public theorems, standard axioms only.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 102 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
