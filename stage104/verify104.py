#!/usr/bin/env python3
"""Build a closed graph of Stage 90–104 source files and audit Stage 104.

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
roots = ['Coupling104','Distinct104']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('104')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104')):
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
    if n.endswith('104') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('104'):
            names += ['Stage104.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
  ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧ p≠q ∧
    (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
      (y+i).factorization p*(x+j).factorization q :=
  distinct104 hx hxy hs

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    False :=
  absolute104 hx hxy hr hb

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧
      (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
        (y+i).factorization p*(x+j).factorization q :=
  width104 hx hxy hs

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y ∣ y-x) (hr : 0<r)
    (hb : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
      n*(x+i).factorization p ≤ r*(y+i).factorization p ∧
      r*(y+i).factorization p ≤ (3*r+n)*(x+i).factorization p) :
    ∃ p : ℕ, Escape96 x y p :=
  widthEscape104 hx hxy hu hr hb

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r) (ht : r≤n)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    False :=
  high104 hx hxy hr ht hb

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r) (ht : 3*n≤r)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    False :=
  low104 hx hxy hr ht hb

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r)
    (ht : 2*n≤r)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    x < 13063 :=
  smallStart104 hx hxy hr ht hb

example {x y k r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x∣y) (h2 : x+2∣y+2)
    (hr : 0<r) (hl : (x+1)^k∣(y+1)^r) (hu : (y+1)^r∣(x+1)^(k+4)) : False :=
  centerScaledFour104 hx hxy hs h0 h2 hr hl hu

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    ∃ j q : ℕ, j≤2 ∧ q.Prime ∧ q∣x+j ∧ ∀ i p : ℕ, i≤2 → p.Prime → p∣x+i →
      (y+j).factorization q * (x+i).factorization p ≤
        (x+j).factorization q * (y+i).factorization p :=
  min104 hx hxy hs

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : cap104 x y) :
    ∃ B : ℕ, 30≤B ∧ B^2∣tail95 x y 1 ∧ B∣y-x :=
  threePowers104 hx hxy hs hu

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (Nat.gcd (tail95 x y 1) (y-x))^2 < 8*tail95 y x 3 :=
  allCost104 hx hxy hm

example {x y m n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hn : 0<n) (hr : 2*n ≤ r) (ht : r≤3*n)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    (tail95 x y 1)^2 * tail95 y x 3 ≤ 64*(y+1) ∧ (tail95 y x 3)^7 ≤ (y+1)^3 :=
  midBand104 hx hxy hm hn hr ht hs hb

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hd : (tail95 x y 1)^2 * tail95 y x 3 ≤ 64*(y+1))
    (hu : (tail95 y x 3)^7 ≤ (y+1)^3) : x < 13063 :=
  middleSharp104 hx hxy hm hd hu

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (y+1)^2 < 648 * tail95 x y 1 * (tail95 y x 3)^3 :=
  size104 hx hxy hm

example {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hn : 0<n)
    (hr : 3*n ≤ r) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    cap104 x y ∧
    (tail95 x y 1)^n * (Nat.gcd (tail95 x y 1) (y-x))^n ≤
      (Nat.gcd (tail95 x y 1) (y-x))^r ∧
    (tail95 y x 3)^r ≤ (y+1)^n :=
  powerBand104 hx hxy hn hr hs hb

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    (∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      10*(x+i).factorization p < 3*(y+i).factorization p) ∨
    (∀ i : ℕ, i≤2 → ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      2*(y+i).factorization p < (x+i).factorization p) :=
  all104 hx hxy hs

example {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hu : cap104 x y) (hi : i≤2)
    (hl : ∀ p : ℕ, p.Prime → p∣y+i →
      (x+i).factorization p ≤ 2*(y+i).factorization p) :
    ∃ j p : ℕ, (j=i ∨ j=1) ∧ p∣x+j ∧ ¬p∣y+j ∧ Escape96 x y p :=
  oneRowEscape104 hx hxy hm hu hi hl

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hd : x+1∣(y+1)^2) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    ∃ i p : ℕ, (i=0 ∨ i=2) ∧ p.Prime ∧ p∣x+i ∧
      3*(x+i).factorization p < (y+i).factorization p ∧
      let P := p^((x+i).factorization p)
      let e := (y+i).factorization p - 3*(x+i).factorization p
      ∃ v : ℤ, v≠0 ∧ (P:ℤ)^2*v=linear104 s t (y-x) i ∧
        (P:ℤ)^2*v ≡ 2*t [ZMOD (loss104 x y : ℤ)] ∧
        v ≡ -(t:ℤ)*(((y-x)/P:ℕ):ℤ)^2 [ZMOD (p:ℤ)^e] ∧
        P^2*v.natAbs ≤ s+2*t+3*t*(y-x) :=
  coupling104 hx hxy hm hd

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let W := tail95 y x 3 * part95 (x+1) (y+1) 2
    let t := reducedStep96 x y m
    (x+1)^2*t^3 < 12*W^2 ∨ (y+1)^2*t^3 < 4*(x+1)^2*W^2 :=
  global104 hx hxy hm

example {x y E B : ℕ} (hxy : x<y)
    (hu : upperRad95 y∣y-x) (he : 0<E) (hb : 0<B)
    (h0 : y∣E*x^3) (h2 : y+2∣E*(x+2)^3)
    (hl : ∀ p : ℕ, p.Prime → p∣y+1 →
      (x+1).factorization p ≤ B.factorization p+(y+1).factorization p)
    (hs : 6*E*B^2 ≤ (x+1)^2) (ht : 2*E*(x+1)^2*B^2 ≤ (y+1)^2) :
    ∃ p : ℕ, p∣x+1 ∧ ¬p∣y+1 ∧ Escape96 x y p :=
  quantitativeEscape104 hxy hu he hb h0 h2 hl hs ht

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x) (hd : x+1∣(y+1)^2) :
    ∃ i p : ℕ, (i=0 ∨ i=2) ∧ p.Prime ∧ p∣x+i ∧
      3*(x+i).factorization p < (y+i).factorization p :=
  forcedEndpoint104 hx hxy hu hd

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x)
    (hl : ∀ p : ℕ, p.Prime → p∣y+1 →
      (x+1).factorization p ≤ 2*(y+1).factorization p)
    (h0 : y∣x^3) (h2 : y+2∣(x+2)^3) :
    ∃ p : ℕ, p∣x+1 ∧ ¬p∣y+1 ∧ Escape96 x y p :=
  endpointEscape104 hx hxy hu hl h0 h2

example {x y E L : ℕ} (hx : 0<x) (hxy : x<y) (hu : upperRad95 y∣y-x)
    (he : 0<E) (h0 : y∣E*x^3) (h2 : y+2∣E*(x+2)^3)
    (hl : L∣(x+1).gcd (y+1)) (hc : L.Coprime (loss104 x y)) :
    ((x+1).gcd (y+1))^2<6*E ∨ L^4 < 8*E^3*(part95 (x+1) (y+1) 2)^4 :=
  compare104 hx hxy hu he h0 h2 hl hc

example {x y E : ℕ} (hx : 0<x) (hxy : x<y) (hu : upperRad95 y∣y-x)
    (he : 0<E) (h0 : y∣E*x^3) (h2 : y+2∣E*(x+2)^3) :
    let G := (x+1).gcd (y+1)
    let d := loss104 x y
    G^2<6*E ∨ G^4<8*E^3*d^4 :=
  fourth104 hx hxy hu he h0 h2

example {x y E : ℕ} (hxy : x<y) (hu : upperRad95 y∣y-x)
    (he : 0<E) (h0 : y∣E*x^3) (h2 : y+2∣E*(x+2)^3) :
    (x+1)^2 < 6*E*(loss104 x y)^2 ∨
    (y+1)^2 < 2*E*(x+1)^2*(loss104 x y)^2 :=
  centerBridge104 hxy hu he h0 h2

example {G d n : ℕ} (_hg : 0<G) (hd : 0<d) (hn : d<n)
    (hc : d.Coprime n) (hs : ∀ p : ℕ, p.Prime → p∣n → p∣G)
    (he : 3*n^2+6*d^2 = 8*n*d+G^2*d^4) : G=3 ∧ d=1 ∧ n=3 :=
  vanishing104 _hg hd hn hc hs he

example {x y E : ℕ} (hx : 0<x) (hxy : x<y)
    (he : 0<E) (h0 : y ∣ E*x^3) (h2 : y+2 ∣ E*(x+2)^3) :
    let X := x+1
    let Y := y+1
    let g := X.gcd Y
    g*Y < E*(6*X^2+2) ∧ g^3 < 2*E*Y :=
  centerGeom104 hx hxy he h0 h2

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (k : ℕ) :
    let M := (central104 x y k)^2 * (reducedStep96 x y m)^3
    let C := edge96 x * tail95 y x 3
    M < C ∧ ((C-1)%M+1)*(y+1)<3*C*(x+1) :=
  centerCost104 hx hxy hm k

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (k a : ℕ) :
    (central104 x y k)^a * (reducedStep96 x y m)^(a+1) * block95 y ∣
      edge96 x * tail95 y x (a+1) * (y-x)^(a+1) :=
  mixedDiv104 hx hxy hm k a

example {x y m p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hp : p.Prime)
    (hd : p ∣ part95 (x+1) (y+1) 1)
    (hs : edge96 x * tail95 y x 3 ≤ p^2 * (reducedStep96 x y m)^3) :
    Escape96 x y p :=
  costEscape104 hx hxy hm hp hd hs

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (x+1)*(reducedStep96 x y m)^3 <
      8*(tail95 y x 3*part95 (x+1) (y+1) 2)^2 :=
  jointSquare104 hx hxy hm

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hd : x+1 ∣ (y+1)^2) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      10*(x+i).factorization p < 3*(y+i).factorization p :=
  strict104 hx hxy hm hd

example {x y E i : ℕ} (hx : 0<x) (hxy : x<y) (he : 0<E)
    (hi : i=0 ∨ i=2) (h : ∀ j : ℕ, j≤2 → j≠i → y+j ∣ E*(x+j)^3) :
    (x+i).gcd (y+i) * (y+1) ≤ 12*E*((x+1)^2+(y+1)) :=
  side104 hx hxy he hi h

example {x y m i E : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2)
    (hd : x+i∣(y+i)^2) (he : 0<E)
    (h : ∀ j : ℕ, j≤2 → j≠i → y+j ∣ E*(x+j)^3) :
    y+1 < 756*E*(tail95 y x 3)^2 :=
  sideHeight104 hx hxy hm hi hd he h

example {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2)
    (hd : x+i∣(y+i)^2) (hu : cap104 x y) : tail95 y x 3 ≤ 2 :=
  sideTenth104 hx hxy hm hi hd hu

example {x y E : ℕ} (hxy : x<y) (he : 0<E) (k : ℕ)
    (h0 : y∣E*x^(2*k)) (h2 : y+2∣E*(x+2)^(2*k)) :
    let n := gain104 x y
    let d := loss104 x y
    let T := y*(y+2)
    n^2*T ≤ 2*E*((2*k*n+d)*(n-d)^(2*k)+d^(2*k+1)*T) :=
  evenBound104 hxy he k h0 h2

example {x y m i p q : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2) (hp : p.Prime)
    (hr : 3*(x+i).factorization p < (y+i).factorization p)
    (hq : q.Prime) (hd : (y+1).factorization q < (x+1).factorization q) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    let P := p^((x+i).factorization p)
    let e := (y+i).factorization p - 3*(x+i).factorization p
    ∃ v : ℤ, v≠0 ∧ (P:ℤ)^2*v=linear104 s t (y-x) i ∧
      (P:ℤ)^2*v ≡ 2*t [ZMOD (q:ℤ)^centerExponent104 x y q] ∧
      v ≡ -(t:ℤ)*(((y-x)/P:ℕ):ℤ)^2 [ZMOD (p:ℤ)^e] ∧
      P^2*v.natAbs ≤ s+2*t+3*t*(y-x) :=
  highDrop104 hx hxy hm hi hp hr hq hd

example {x y m i p q B : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2) (hp : p.Prime)
    (hr : 3*(x+i).factorization p < (y+i).factorization p)
    (hq : q.Prime) (hd : (y+1).factorization q < (x+1).factorization q)
    (reject : ∀ a b v : ℤ, v≠0 → v.natAbs < B →
      a^2*v ≡ 2*(reducedStep96 x y m:ℤ) [ZMOD (q:ℤ)^centerExponent104 x y q] →
      ¬ v ≡ -(reducedStep96 x y m:ℤ)*b^2
        [ZMOD (p:ℤ)^((y+i).factorization p - 3*(x+i).factorization p)]) :
    (p^((x+i).factorization p))^2*B ≤
      scale96 x y+2*reducedStep96 x y m+3*reducedStep96 x y m*(y-x) :=
  liftBound104 hx hxy hm hi hp hr hq hd reject

example {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    let A := x.gcd y * (x+2).gcd (y+2) *
      (part95 y x 3 * part95 (y+2) (x+2) 3) * obstruction104 s t (x+1)
    y*(y+2) ∣ A ∧ y*(y+2) ≤ A :=
  shiftBound104 hx hxy hm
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
        if bool(extra) != (name.split('.')[1] in {'absolute104','width104','widthEscape104','distinct104'}):
            raise RuntimeError('Unexpected compiler trust '+name)
    print(f'PASS. {sum(n.endswith("104") for n in src)} new modules, {len(report)} public theorems, {native} with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 104 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
