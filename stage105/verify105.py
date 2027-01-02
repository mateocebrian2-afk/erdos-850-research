#!/usr/bin/env python3
"""Build a closed graph of Stage 90–105 source files and audit Stage 105.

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
roots = ['Main105']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('105')):
        return
    path = stage.parent / ('stage'+re.search(r'\d+$',name).group()) / (name+'.lean')
    s = path.read_text()
    if re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe)\b', s):
        raise SystemExit('Unexpected declaration in '+name)
    if 'native_decide' in s and name not in ('FinStep95','Solo93','Balance90'):
        raise SystemExit('Unexpected native code in '+name)
    src[name] = path
    deps[name] = set()
    for mod in re.findall(r'^import\s+(\w+)\b', s, re.M):
        if mod in ('Mathlib', 'Init'):
            continue
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105')):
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
    output = run('lean','-j2',*extra,'-o',n+'.olean',n+'.lean')
    if n in ('Grid92','Trial94','Slide95'):
        run('leanc','-O3','-DLEAN_EXPORTING','-fPIC','-shared','-o','lib'+n+'.so',n+'.c')
    if n.endswith('105') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('105'):
            names += ['Stage105.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y c i d : ℕ} (hx : 6≤x) (hxy : x<y)
    (hc : block95 y*c=edge96 x * tail95 y x 3 * form105 (x+1) (y+1))
    (hi : i≤2) (hd : d∣x+i) (ho : d.Coprime 2) :
    d∣c ↔ common105 x y i*d ∣ 5*(x+i)^3+weight105 i*(y+i) :=
  localTest105 hx hxy hc hi hd ho

example {x y : ℕ} (hx : 0<x) (hxy : x<y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
  ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧ p≠q ∧
    (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
      (y+i).factorization p*(x+j).factorization q :=
  twoSites105 hx hxy hs

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x)
    (h : ∀ i j p q : ℕ, i≤2 → j≤2 → i≠j → p.Prime → q.Prime → p∣y+i → q∣y+j → p≠q →
      (y+i).factorization p*(x+j).factorization q ≤
        (3*(x+j).factorization q+(y+j).factorization q)*(x+i).factorization p) :
    ∃ p : ℕ, Escape96 x y p :=
  escape105 hx hxy hu h

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) :
    let S := tail95 y x 3
    ∃ i j p q c : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧ p≠q ∧
      (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
        (y+i).factorization p*(x+j).factorization q ∧
      0<c ∧ block95 y*c=edge96 x*S*form105 (x+1) (y+1) ∧
      (tail95 x y 1*S).gcd c ∣ 40 ∧ p∣S ∧ (5<p → ¬p∣c) ∧
      (5<q → q∣c → (y+j).factorization q=3*(x+j).factorization q) :=
  paired105 hx hxy hs

example {x y m : ℕ} (hx : 6≤x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let D := tail95 x y 1
    let S := tail95 y x 3
    let L := Nat.gcd (tail95 y x 1) ((y-x)^2)
    let t := reducedStep96 x y m
    ∃ c : ℕ, 0<c ∧ block95 y*c=edge96 x*S*form105 (x+1) (y+1) ∧
      (5*(x+1)^2-4)*(L*c) ≡ 4*t [MOD D] ∧ D.gcd (L*c) ∣ 4 ∧
      S.gcd c ∣ edge96 x * 5 ∧ (D*S).gcd c ∣ 40 :=
  commonQuotient105 hx hxy hm

example {x y c : ℕ} (hx : 6≤x) (hxy : x<y)
    (hu : upperRad95 y∣y-x)
    (hc : block95 y*c=edge96 x * tail95 y x 3 * form105 (x+1) (y+1)) :
    (tail95 y x 3).gcd c ∣ edge96 x * 5 :=
  copRise105 hx hxy hu hc

example {x y c i p : ℕ} (hx : 6≤x) (hxy : x<y)
    (hu : upperRad95 y∣y-x)
    (hc : block95 y*c=edge96 x * tail95 y x 3 * form105 (x+1) (y+1))
    (hi : i≤2) (hp : p.Prime) (h5 : 5<p) (hb : p∣y+i) (hd : p∣c) :
    (y+i).factorization p = 3*(x+i).factorization p :=
  exactTriple105 hx hxy hu hc hi hp h5 hb hd

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) : across105 x y :=
  different105 hx hxy hs

example {x y i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hp : p.Prime)
    (ha : p∣x+i) (hv : 4*(x+i).factorization p ≤ (y+i).factorization p) : across105 x y :=
  high105 hx hxy hs hi hp ha hv

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hd : ∀ i : ℕ, i≤2 → x+i∣y+i) : across105 x y :=
  pure105 hx hxy hs hd

example {x y k r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x∣y) (h2 : x+2∣y+2)
    (hr : 0<r) (hl : (x+1)^k∣(y+1)^r) (hu : (y+1)^r∣(x+1)^(k+5)) : False :=
  centerScaledFive105 hx hxy hs h0 h2 hr hl hu

example {x y j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hj : j=0 ∨ j=2)
    (hd : x+j∣y+j) (hc : x+1∣y+1) (hu : y+1∣(x+1)^4) : False :=
  endpointCenterFour105 hx hxy hs hj hd hc hu

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hy : 6*(x+1)^5≤(y+1)^3) :
    let E := edge96 x * tail95 y x 3
    let h := Nat.gcd (part95 (x+1) (y+1) 1) ((y+1)^2)
    ∃ c : ℕ, 0<c ∧ block95 y*c=E*form105 (x+1) (y+1) ∧ c+h≤E :=
  centerCost105 hx hxy hm hy

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let s := scale96 x y
    let t := reducedStep96 x y m
    risePart96 x y 0 2 * risePart96 x y 2 2 ∣ 2*s+t+3*t*(x+1)^2 :=
  linearEdges105 hx hxy hm

example {x y m A : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ha : A∣y-x) (hc : A.Coprime (tail95 y x 1)) :
    A^2 * reducedStep96 x y m < edge96 x * tail95 y x 3 :=
  inactive105 hx hxy hm ha hc

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (k : ℕ) :
    let W := edge96 x * (y-x)^(k+1)
    tail95 x y (k+1) = block95 x / Nat.gcd (block95 x) W ∧
    tail95 y x (k+1) = block95 y / Nat.gcd (block95 y) W :=
  tailGcd105 hx hxy hm k

example {x y m c : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hc : tail95 y x 1*c=tail95 y x 3*lin105 (scale96 x y) (reducedStep96 x y m) (x+1)) :
    let D := tail95 x y 1
    let L := Nat.gcd (tail95 y x 1) ((y-x)^2)
    let t := reducedStep96 x y m
    (5*(x+1)^2-4)*(L*c) ≡ 4*t [MOD D] :=
  modLoss105 hx hxy hm hc

example {x y m i : ℕ} (hx : 7573500≤x) (hxy : x<y)
    (ht : y+1<(x+1)^2) (hm : y-x=m*upperRad95 y)
    (hs : ∀ j : ℕ, j≤2 → same98 (x+j) (y+j)) (hi : i≤2)
    {l u : ℝ} (hl : 0≤l) (hu : l≤u) (hu1 : u≤1)
    (ha : interval105 x y i l u)
    (hb : ∀ j : ℕ, j≤2 → j≠i → interval105 x y j u l) : False :=
  exclude105 hx hxy ht hm hs hi hl hu hu1 ha hb

example {x y m : ℕ} (hx : 7573500≤x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {u : ℝ} (hu : 0≤u) (h3 : 3*u≤1)
    (hc : ∀ i p : ℕ, i≤2 → p.Prime → p∣x+i →
      ((y+i).factorization p:ℝ) ≤ (3+u)*((x+i).factorization p:ℝ)) :
    3*Real.log y ≤ 5*Real.log x ∧ 18*Real.log 2 ≤ 5*u*Real.log x :=
  small105 hx hxy hm hs hu h3 hc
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
    native = 0
    for name, ax in report:
        extra = {a.strip() for a in ax.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
        if extra:
            if extra != {'Lean.ofReduceBool','Lean.trustCompiler'}:
                raise RuntimeError('Unexpected axioms '+name)
            native += 1
        if bool(extra) != (name.split('.')[1] in {'different105','twoSites105','escape105','paired105'}):
            raise RuntimeError('Unexpected compiler trust '+name)
    print(f'PASS. {sum(n.endswith("105") for n in src)} new modules, {len(report)} public theorems, {native} with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 105 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
