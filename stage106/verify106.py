#!/usr/bin/env python3
"""Build a closed graph of Stage 90–106 source files and audit Stage 106.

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
roots = ['Step106']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('106')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106')):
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
    if n.endswith('106') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('106'):
            names += ['Stage106.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1) :
    ∃ t p q r : ℕ, 2*(y-x)=t*block95 x ∧ 2<t ∧ p≠q ∧ p≠r ∧ q≠r ∧
      rise106 x y 0 p 4 ∧ rise106 x y 1 q 6 ∧ rise106 x y 2 r 4 ∧
      (rise106 x y 0 p 6 ∨ rise106 x y 2 r 6) ∧
      p*r∣t+1 ∧ p^(x.factorization p)*r^((x+2).factorization r)∣2*(t+1) ∧
      q^(2*(x+1).factorization q)∣t-2 :=
  step106 hx hxy hs hd

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : 1<tail95 x y 1) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧
       (p.Prime ∧ p∣x+i ∧ 3*(x+i).factorization p<(y+i).factorization p) ∧
       (q.Prime ∧ q∣x+j ∧ (y+j).factorization q<(x+j).factorization q) :=
  (pivot106 hx hxy hs).mp hd

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    (1<tail95 x y 1 ∧ mixed106 x y) ∨ (tail95 x y 1=1 ∧ threeRises106 x y) :=
  alternatives106 hx hxy hs

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1) :
    threeRises106 x y :=
  noLoss106 hx hxy hs hd

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : y-x=m*upperRad95 y)
    (hd : tail95 x y 1=1) : x%8=y%8 ∧ m%4=0 :=
  noLossResidue106 hx hxy hs hm hd

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x) (hd : 1<tail95 x y 1)
    (h : ∀ i j p q : ℕ, i≤2 → j≤2 → i≠j → p.Prime → q.Prime → p∣y+i → q∣y+j → p≠q →
      3*(x+i).factorization p<(y+i).factorization p →
      (x+j).factorization q≤(y+j).factorization q) :
    ∃ q : ℕ, Escape96 x y q :=
  escape106 hx hxy hu hd h

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hd : 1<tail95 x y 1) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ rise106 x y i p 3 ∧ drop106 x y j q ∧
      p∣tail95 y x 3 ∧ q∣tail95 x y 1 ∧ p*q∣y-x :=
  simultaneous106 hx hxy hs hd

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    1<tail95 x y 1 ↔ mixed106 x y :=
  pivot106 hx hxy hs

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    mixed106 x y ↔ ¬monotone106 x y :=
  mixedIff106 hx hxy hs

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hc : x+1∣y+1)
    (h0 : ¬x∣y) (h2 : ¬x+2∣y+2) : mixed106 x y :=
  bothDrop106 hx hxy hs hc h0 h2

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hd : 1<tail95 x y 1) :
    wideDrop106 x y :=
  gapDrop106 hx hxy hs hd

example {x y i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hd : ¬monotone106 x y)
    (hi : i≤2) (hp : rise106 x y i p 4) : wideDrop106 x y :=
  largeGap106 hx hxy hs hd hi hp

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : ∀ i : ℕ, i≤2 → x+i∣y+i) :
    ¬ y+1∣(x+1)^6 ∧ (¬ y∣x^6 ∨ ¬ y+2∣(x+2)^6) :=
  pure106 hx hxy hs hd

example {x y : ℕ} (hx : 6≤x) (hxy : x<y)
    (h0 : x∣y) (hc : x+1∣y+1) (h2 : x+2∣y+2)
    (hu : y∣x^6) (hv : y+2∣(x+2)^6) : False :=
  sixthPure106 hx hxy h0 hc h2 hu hv

example {x y : ℕ} (hx : 6≤x) (hxy : x<y)
    (hg : 6≤(x+1).gcd (y+1))
    (h0 : x∣y) (h2 : x+2∣y+2) (u0 : y∣x^4) (u2 : y+2∣(x+2)^4) : False :=
  fourthEdges106 hx hxy hg h0 h2 u0 u2

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x∣y) (h2 : x+2∣y+2) :
    ¬ y∣x^4 ∨ ¬ y+2∣(x+2)^4 :=
  endpointFour106 hx hxy hs h0 h2

example {x y v z : ℕ} (hx : 6≤x) (hxy : x<y)
    (h0 : x∣y) (h2 : x+2∣y+2) (hv : y*v=x^4) (hz : (y+2)*z=(x+2)^4)
    (he : (x+2)*z=x*v+16*(x+1)) : False :=
  nonzeroEdges106 hx hxy h0 h2 hv hz he

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h0 : x∣y) (h2 : x+2∣y+2) (u0 : y∣x^3) : False :=
  leftEdges106 hx hxy hs h0 h2 u0

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h0 : x∣y) (h2 : x+2∣y+2) (u2 : y+2∣(x+2)^3) : False :=
  rightEdges106 hx hxy hs h0 h2 u2

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (h0 : y∣x^3) : False :=
  leftFree106 hx hxy hs hc h0

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (hd : x∣y) (hu : y∣x^4) : False :=
  leftFour106 hx hxy hs hc hd hu

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (hr : 0<r) (hl : x^n∣y^r) (hu : y^r∣x^(n+3)) :
    r<n ∧ ∃ b : ℤ, (x:ℤ)=b*(b+1) ∧ (-(y:ℤ))^r=(-(x:ℤ))^n*b^3 :=
  leftBand106 hx hxy hs hc hr hl hu

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (hr : 0<r) (hl : x^n∣y^r) (hu : y^r∣x^(n+3)) :
    r<n ∧ (x+1).gcd ((y+1)/(x+1)) ∣ n^2+3*n+3 ∧
    ∀ d : ℕ, d∣x+2 → d∣y+2 → d.Coprime 2 →
      (d:ℤ) ∣ 8*((2:ℤ)^(n-r))^2-5*2^(n-r)+1 :=
  leftNorm106 hx hxy hs hc hr hl hu

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : monotone106 x y) :
    (∃ p, rise106 x y 0 p 4) ∧ (∃ p, rise106 x y 1 p 6) ∧
    (∃ p, rise106 x y 2 p 4) ∧ (∃ i p, (i=0 ∨ i=2) ∧ rise106 x y i p 6) :=
  purePositions106 hx hxy hs hd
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
        if bool(extra) != (name.split('.')[1] in {'gapDrop106'}):
            raise RuntimeError('Unexpected compiler trust '+name)
    print(f'PASS. {sum(n.endswith("106") for n in src)} new modules, {len(report)} public theorems, {native} with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 106 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
