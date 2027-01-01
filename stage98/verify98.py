#!/usr/bin/env python3
"""Build a closed graph of Stage 95–98 source files and audit Stage 98.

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
roots = ['Lift98','Example98','PairThree98','PairSeven98','PairPower98','RankProduct98','SyncEscape98']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('98')):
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
        if not mod.endswith(('95','96','97','98')):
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
        if n.endswith('98'):
            names += ['Stage98.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {y n : ℕ} (hy : 0<y) (hn : 0<n) :
    (¬∃ x, match98 x y) ↔
      ∃ k, primePower98 k ∧ k^n≤constant98 n*(y+2) ∧
        ∃ S : Finset ℕ, S.card^n≤listConstant98 n*(y+3) ∧
          closed98 (upperRad95 y) (upperRad95 y*k) (y+3) S ∧ barred98 y (upperRad95 y) k S :=
  sparseIff98 hy hn

example {y k : ℕ} {S : Finset ℕ} (hk : 0<k)
    (hs : closed98 (upperRad95 y) (upperRad95 y*k) (y+3) S)
    (hb : barred98 y (upperRad95 y) k S)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  sparseEscape98 hk hs hb hx hxy hm

example {y n F : ℕ} (hy : 0<y) (hn : 0<n)
    (cert : Forced97 y (upperRad95 y) 2 F) (hf : 0<F) (hr : upperRad95 y∣F) :
    ∃ k, primePower98 k ∧ k^n≤constant98 n*(y+2) ∧
      ((∃ x, match98 x y) ↔ rankJoint98 y F k) :=
  liftExact98 hy hn cert hf hr

example {y F i : ℕ} (cert : Forced97 y (upperRad95 y) 2 F)
    (h4 : 4∣F) (hi : i=0 ∨ i=2) (hb : (y+i)%4=2)
    (ho : ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p≠2 ∧ q≠2 ∧ p∣y+i ∧ q∣y+i)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  singleOddEscape98 cert h4 hi hb ho hx hxy hm

example {n d u v : ℕ} (hd : 0<d) (hn : d<n)
    (hu : v<u) (h1 : Nat.Coprime d n) (h2 : Nat.Coprime v u) :
    ratioTest98 n d u v ↔ ∃ x y : ℕ, realized98 x y n d u v :=
  exactRatio98 hd hn hu h1 h2

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i : ℕ} (hi : i=0 ∨ i=2) (he : 2∣x+i)
    {r s : ℕ} (hr : 0<r) (hsp : 0<s) :
    ((x+i)/2)^r ≠ ((y+i)/2)^s :=
  rankHalf98 hx hxy hs hi he hr hsp

example {x y a b c d e f a' b' c' d' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ho : x%2=1 ∨ x%4=y%4)
    (h : sixProduct98 x y a b c d e f=sixProduct98 x y a' b' c' d' e' f') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' :=
  rankSix98 hx hxy hs ho h

example {x y a b c d e f a' b' c' d' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h : sixProduct98 x y a b c d e f=sixProduct98 x y a' b' c' d' e' f')
    (ho : a=a' ∨ b=b' ∨ e=e' ∨ f=f') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' :=
  rankFive98 hx hxy hs h ho

example {x y m k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hk : k≤2) (hq : ∀ u : ℕ, u≤2 → u≠k → ¬oddChange97 x y u) (he : 2∣m) :
    8∣m ∧ (k=1 → 16∣m) :=
  powerConcentrated98 hx hxy hm hs hk hq he

example {y : ℕ} (hy : 0<y) (color : ℕ → ℕ) (hc : ∀ p : ℕ, color p≤2) :
    ¬colorTrial98 y (upperRad95 y) color ↔
      ∀ x : ℕ, 0<x → x<y → upperRad95 y ∣ y-x → ∃ p : ℕ, Escape96 x y p :=
  colorRejection98 hy color hc

example {x : ℕ} (hx : 0<x) (hxy : x<4374)
    (hs : ∀ i : ℕ, i≤1 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣4374+i)) : False :=
  noPair4374 hx hxy hs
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
    print(f'PASS. {sum(n.endswith("98") for n in src)} new modules, {len(report)} public theorems, standard axioms only.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 98 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
