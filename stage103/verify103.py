#!/usr/bin/env python3
"""Build a closed graph of Stage 95–103 source files and audit Stage 103.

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
roots = ['Local103','Pair103']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('103')):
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
        if not mod.endswith(('95','96','97','98','99','100','101','102','103')):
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
        if n.endswith('103'):
            names += ['Stage103.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage102 Stage103']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r)
    (hl : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r)
    (hu : ∀ i : ℕ, i≤2 → (y+i)^r ∣ (x+i)^(n+3)) : False :=
  absoluteBand103 hx hxy hr hl hu

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y ∣ y-x) {r s : ℕ} (hr : 0<r) (hsp : 0<s) :
    (x+2)^r ≠ (y+2)^s :=
  upperRightRank103 hx hxy hu hr hsp

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y ∣ y-x) (hr : 0<r)
    (hc : ∀ p : ℕ, p.Prime → p∣y+1 →
      (x+1).factorization p ≤ (y+1).factorization p)
    (hb : ∀ p : ℕ, p.Prime → p∣y+2 →
      n*(x+2).factorization p ≤ r*(y+2).factorization p ∧
      r*(y+2).factorization p ≤ (n+3)*(x+2).factorization p) :
    ∃ i p : ℕ, (i=1 ∨ i=2) ∧ p∣x+i ∧ ¬p∣y+i ∧ Escape96 x y p :=
  localEscape103 hx hxy hu hr hc hb

example {x y : ℕ} (hx : 0<x) (hxy : x<y) (hu : upperRad95 y ∣ y-x) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
        3*(x+i).factorization p < (y+i).factorization p :=
  upperJump103 hx hxy hu

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ ((i=2 ∧ j=2) ∨ j=1) ∧
      p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧ p≠q ∧
      (2*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
        (y+i).factorization p*(x+j).factorization q :=
  pair103 hx hxy hs

example {x y n r m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hr : 0<r)
    (h : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
      n*(x+i).factorization p ≤ r*(y+i).factorization p ∧
      r*(y+i).factorization p ≤ (n+3)*(x+i).factorization p) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  bandEscape103 hx hxy hm hr h

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (n : ℕ) {r : ℕ} (hr : 0<r) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      (r*(y+i).factorization p < n*(x+i).factorization p ∨
       (n+3)*(x+i).factorization p < r*(y+i).factorization p) :=
  outside103 hx hxy hs n hr

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (h : ∀ i : ℕ, i≤2 → y+i ∣ (x+i)^3) : False :=
  noCube103 hx hxy h

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : (x+2)^n ∣ (y+2)^r) :
    let t := loss103 (x+1) (y+1)
    ((y+2)^r ∣ (x+2)^(n+2) → (x+1).gcd (y+1)+2*t≤t^2) ∧
    ((y+2)^r ∣ (x+2)^(n+3) → 1<t ∧ x+1<4*t^7) :=
  rightLoss103 hx hxy hs hr hl

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : (x+1)^n ∣ (y+1)^r) :
    let t := loss103 x y
    ((y+1)^r ∣ (x+1)^(n+2) → x.gcd y+2*t≤t^2) ∧
    ((y+1)^r ∣ (x+1)^(n+3) → 1<t ∧ x<4*t^7) :=
  centerLoss103 hx hxy hs hr hl

example {x y n r m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hr : 0<r)
    (hl : (x+2)^n ∣ (y+2)^r) (hu : (y+2)^r ∣ (x+2)^(n+3))
    (hsmall : loss103 (x+1) (y+1)=1 ∨ 4*loss103 (x+1) (y+1)^7≤x+1) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  rightIntervalEscape103 hx hxy hm hr hl hu hsmall

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : x^n ∣ y^r) (hu : y^r ∣ x^(n+2)) :
    let M := (x+1).gcd (y+1)
    let t := (x+1)/M
    M≤t^2+2*t :=
  leftBand103 hx hxy hs hr hl hu

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : (x+1)^n ∣ (y+1)^r) (hu : (y+1)^r ∣ (x+1)^(n+2)) :
    span99 x y < x+1 :=
  centerBand103 hx hxy hs hr hl hu

example {x y n r s m : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r) (hs' : 0<s)
    (hc : (x+1)^n ∣ (y+1)^r) (hc' : (y+1)^r ∣ (x+1)^(n+2))
    (hf : (x+2)^m ∣ (y+2)^s) (hf' : (y+2)^s ∣ (x+2)^(m+2)) :
    (x+1)*(x+2)^3 < (2*tail95 x y 1)^3 :=
  simultaneous103 hx hxy hs hr hs' hc hc' hf hf'

example {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r≤s) :
    let A := num103 x y r s
    let B := den103 x y r s
    (x+1)^2 < s*(A 0*(B 1)^2*A 2) ∧
    (x+1)^2 < (s*(s+1))*(A 0*B 1*B 2) ∧
    (r<s → (x+2)^2 < s^2*(A 0*A 1*B 2)) :=
  mixed103 hx hxy hr hrs

example {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r≤s) :
    let A := num103 x y r s
    let B := den103 x y r s
    let N := A 0*A 1*A 2
    let D := B 0*B 1*B 2
    (x+1)^4 * x^s * (y+2)^r * max ((x+1)^s) ((y+1)^r) <
      (s*(s+1))^2 * (N*D) * (x+2)^s * y^r * min ((x+1)^s) ((y+1)^r) :=
  mixedProduct103 hx hxy hr hrs

example {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r≤s) (h : 4*s≤x+2) :
    let A := num103 x y r s
    let B := den103 x y r s
    let N := A 0*A 1*A 2
    let D := B 0*B 1*B 2
    (x+1)^4 * max ((x+1)^s) ((y+1)^r) <
      2 * (s*(s+1))^2 * (N*D) * min ((x+1)^s) ((y+1)^r) :=
  mixedShort103 hx hxy hr hrs h

example {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) :
    let S := (y+i).primeFactors
    let a := (x+i).factorization
    let b := (y+i).factorization
    let C := if i=2 then 2 else 4
    ∃ p q : ℕ, p∈S ∧ q∈S ∧ p≠q ∧
      (∀ t∈S, b t*a p ≤ b p*a t ∧ a t*b q ≤ a q*b t) ∧
      ∀ k : ℕ, 0<k →
        let L := bits99 (window99 x y i) k
        let A := mass99 S (fun p => bits99 p k) (x+i)
        4*L^2*a p*a q + C*A^2*a p*b q ≤ C*A^2*b p*a q :=
  uniformSlopes103 hx hxy hs hi

example {x y n : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hn : 2≤n)
    (hh : (n+2)^2*(x+2)^n ≤ y+2) (hl : (n-1)*n*y ≤ (x+1)^2*x^(n-1)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧
      (n+2)*(x+i).factorization p < (y+i).factorization p ∧
      (y+j).factorization q < (n-1)*(x+j).factorization q :=
  jumps103 hx hxy hs hn hh hl

example {x y r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : 0<r) (hrs : r<s) (hh : s^2*(x+2)^(s-2) ≤ (y+2)^r) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      s*(x+i).factorization p < r*(y+i).factorization p :=
  highJump103 hx hxy hs hr hrs hh

example {x y r t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : 0<r) (hrt : r≤t) (hl : t*(t+1)*y^r ≤ (x+1)^2*x^t) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣y+i ∧
      r*(y+i).factorization p < t*(x+i).factorization p :=
  lowJump103 hx hxy hs hr hrt hl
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
    print(f'PASS. {sum(n.endswith("103") for n in src)} new modules, {len(report)} public theorems, standard axioms only.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 103 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
