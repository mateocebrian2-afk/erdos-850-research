#!/usr/bin/env python3
"""Build a closed graph of Stage 90–108 source files and audit Stage 108.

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
roots = ['Cost108']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('108')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108')):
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
    if n.endswith('108') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('108'):
            names += ['Stage108.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y t D : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hc : (x+1)^3∣2*(y+1))
    (hD : 0<D) (hdiv : t+1∣D*((y/x)*((y+2)/(x+2))))
    (hsmall : 2*D*(x+3)≤(x+1)^2 ∨ ((3∣x+1 ∨ ¬3∣t+1) ∧ 2*D≤(x+1)^2)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  newPrimeCost108 hx hxy ht hc hD hdiv hsmall

example {x y t D : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hD : 0<D) (hdiv : t+1∣D*((y/x)*((y+2)/(x+2))))
    (h : (x+1)^3∣2*(y+1)) :
    (x+1)^2<2*D*(x+3) ∧ (3∣x+1 ∨ ¬3∣t+1 → (x+1)^2<2*D) :=
  cost108 hx hxy hs hd ht hD hdiv h

example {x t G U V A C D : ℕ} (hx : 6≤x) (hg : 6≤G) (hu : 0<U)
    (hD : 0<D) (hE : t+1=G*U) (hH : x*(x+2)=G*V) (hc : U.Coprime V)
    (ha : 2*A=2+t*(x+1)*(x+2)) (hb : 2*C=2+t*(x+1)*x)
    (hs : ∀ p : ℕ, p.Prime → p∣A*C → p∣G)
    (hd : t+1∣D*(A*C)) :
    U≤D*(x+3) ∧ (3∣x+1 ∨ ¬3∣t+1 → U≤D) :=
  residual108 hx hg hu hD hE hH hc ha hb hs hd

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hc : (x+1)^2∣y+1)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  newPrime108 hx hxy ht hred hc hn

example {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hc : (x+1)^3∣2*(y+1))
    (hdiv : t+1∣(y/x)*((y+2)/(x+2))) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  newPrimeProduct108 hx hxy ht hc hdiv

example {x y : ℕ} (hxy : x<y) (hm : monotone106 x y)
    (hf : ¬ (∀ i : ℕ, i≤2 → same98 (x+i) (y+i))) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  outside108 hxy hm hf

example {x y t : ℕ} (hxy : x<y) (ht : 2*(y-x)=t*block95 x) :
    x∣y ∧ x+2∣y+2 :=
  sides108 hxy ht

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hc : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J :=
  squareRank108 hx hxy hs hd ht hred hc

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (x+1).factorization p≤(y+1).factorization p ∧
      (y+1).factorization p<2*(x+1).factorization p ∧
      6*(x+1).factorization q<(y+1).factorization q :=
  splitCenter108 hx hxy hs hd ht hred hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x)
    (hred : reduced107 t J K) (hk : x+1∣K) : (x+1)^2∣y+1 :=
  centerCriterion108 hx hxy hm ht hred hk

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let Z := x*(x+2)
    let W := (y/x)*((y+2)/(x+2))
    t+1=3*M ∧ M%3=1 ∧ 10≤M ∧ M∣Z ∧ K<x+1 ∧
    12*M+40*M^2+2*M^3≤3*Z ∧
    (∀ k : ℕ, M^k≤2^k*((y+2)/(x+2)) → M^k∣W) ∧
    (382≤M → M^4∣W ∧ M^4<9*Z) ∧
    (3538≤M → M^5∣W ∧ M^5<27*Z) ∧
    (32566≤M → M^6∣W ∧ M^6<81*Z) ∧
    (99370≤M → M^7∣W ∧ M^7<81*Z) ∧
    (906214≤M → M^8∣W ∧ M^8<243*Z) ∧
    (8243170≤M → M^9∣W ∧ M^9<729*Z) ∧
    (224532838≤M → M^10∣W ∧ M^10<6561*Z) :=
  large108 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K) (hc : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J :=
  nineRank108 hx hxy hs hd ht hred h3 h9 hc

example {x y t J K M : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (hm : t+1=3*M) (hm3 : M%3=1)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    10≤M ∧ M∣x*(x+2) ∧ M^3∣(y/x)*((y+2)/(x+2)) ∧
    (∀ k : ℕ, M^k≤2^k*((y+2)/(x+2)) → M^k∣(y/x)*((y+2)/(x+2))) ∧
    12*M+40*M^2+2*M^3≤3*(x*(x+2)) :=
  bridge108 hx hxy hs hd ht hred h3 hm hm3 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h9 : ¬9∣K) (hX : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J :=
  fullSmallK108 hx hxy hs hd ht hred h9 hX

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : ¬3∣x+1)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K ∧ (y+1).factorization p=(x+1).factorization p :=
  fixedSmallK108 hx hxy hs hd ht hred h3 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : ¬3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    t+1∣(y/x)*((y+2)/(x+2)) :=
  bridgeStrip108 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : ¬3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    t+1∣x*(x+2) :=
  fullStrip108 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : ¬3∣x+1) (h9 : 9∣K) (hc : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J :=
  rankStrip108 hx hxy hs hd ht hred h3 h9 hc

example {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) :
    let M := (y/x)*((y+2)/(x+2))
    let B := (y+1)/(x+1)
    ∃ G U V Z : ℕ, G=(t+1).gcd (x*(x+2)) ∧ t+1=G*U ∧ x*(x+2)=G*V ∧ U.Coprime V ∧
      4*M=G*Z ∧
      (∀ d : ℕ, d∣G → (d∣Z ↔ 4*U ≡ 3*V [MOD d])) ∧
      (∀ d : ℕ, d∣(x+1)^2 → (d∣2*B ↔ d∣U+3*V)) ∧
      (∀ l : ℕ, l.Prime → l∣M/G.gcd M → 4*U ≡ 3*V [MOD l]) ∧
      (∀ l : ℕ, l.Prime → l∣B → l∣U+3*V) ∧
      (t+1∣M → U∣(x-1)*(x+3) ∧ ∃ n : ℕ, U=3^n) ∧
      4*U≠3*V ∧ 2*(4*(U:ℤ)-3*V)+(x:ℤ)*(x+2)*(8*(U:ℤ)-V)≠0 ∧
      ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧
        rise106 x y 0 p 4 ∧ rise106 x y 1 q 6 ∧ rise106 x y 2 r 4 ∧
        (rise106 x y 0 p 6 ∨ rise106 x y 2 r 6) ∧
        (let a := x.factorization p
         let b := (x+2).factorization r
         let k := (x+1).factorization q
         let F := 4*(U:ℤ)-3*V
         (p:ℤ)^a*(r:ℤ)^b ∣ F ∧
         (p:ℤ)^(2*a)*(r:ℤ)^(2*b) ∣ 2*F+(x:ℤ)*(x+2)*(8*(U:ℤ)-V) ∧
         q^(2*k)∣U+3*V ∧ U+3*V ≡ (2*U+V)*(x+1)^2 [MOD q^(4*k)]) :=
  compressEdge108 hx hxy hs hd ht

example {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hdiv : t+1∣(y/x)*((y+2)/(x+2))) :
    ¬ (x+1)^3∣2*(y+1) :=
  escapeEdge108 hx hxy hs hd ht hdiv

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hdiv : t+1∣(y/x)*((y+2)/(x+2))) :
    (∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣(y+1)/(x+1) ∧ (y+1).factorization p=(x+1).factorization p) ∧
    ∀ p : ℕ, p.Prime → p∣(y+1)/(x+1) →
      p≠3 ∧ K.factorization p=2*(x+1).factorization p ∧ rise106 x y 1 p 6 :=
  rankEdge108 hx hxy hs hd ht hred hn hdiv

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hdiv : t+1∣(y/x)*((y+2)/(x+2))) (hc : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J :=
  fullRankEdge108 hx hxy hs hd ht hred hdiv hc

example {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) :
    T%48=3 ∧ (∀ p : ℕ, p.Prime → p∣K → p%8=1 ∨ p%8=7) ∧
    (∃ w Z : ℕ, K=w^2 ∧ x+1=w*Z ∧ w.Coprime Z) ∧
    ∀ n : ℕ, 2^(n+2)≤K →
      K^(n+1)<(y+1)/(x+1) ∧ K^n<(x+1)^2 ∧ (x+2)*(2+2*T)^n<y+2 ∧
      ∀ u v : ℕ, y∣x^(u+1) → y+2∣(x+2)^(v+1) →
        n<u ∧ n<v ∧ n*(u+v)<u*v :=
  exceptionalOdd108 hx hxy hs hd ht hT ho hc

example {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (h3 : ¬3∣K) (h48 : T%48≠3) :
    freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T :=
  fullOdd108 hx hxy hs hd ht hT ho h3 h48

example {x y T K n : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) (hn : 2^(n+2)≤K) :
    (∃ p, rise106 x y 0 p (n+1)) ∧ (∃ p, rise106 x y 2 p (n+1)) ∧
    (∃ i p, (i=0 ∨ i=2) ∧ rise106 x y i p (2*n+1)) ∧
    (∃ p, rise106 x y 1 p (2*n+3)) :=
  risesOdd108 hx hxy hs hd ht hT ho hc hn

example {M x A C : ℕ} (hm : 10≤M) (h3 : M%3=1) (hx : 6≤x)
    (hx3 : 3∣x+1) (hz : M∣x*(x+2))
    (ha : 2*A=2+(3*M-1)*(x+1)*(x+2)) (hc : 2*C=2+(3*M-1)*x*(x+1))
    (hd : M^3∣A*C) (hf : ∀ i : ℕ, M^i < 2^i*C → M^i∣A*C) :
    let Z := x*(x+2)
    12*M+40*M^2+2*M^3≤3*Z ∧
    (382≤M → M^4∣A*C ∧ M^4<9*Z) ∧
    (3538≤M → M^5∣A*C ∧ M^5<27*Z) ∧
    (32566≤M → M^6∣A*C ∧ M^6<81*Z) ∧
    (99370≤M → M^7∣A*C ∧ M^7<81*Z) ∧
    (906214≤M → M^8∣A*C ∧ M^8<243*Z) ∧
    (8243170≤M → M^9∣A*C ∧ M^9<729*Z) ∧
    (224532838≤M → M^10∣A*C ∧ M^10<6561*Z) :=
  bootstrapThree108 hm h3 hx hx3 hz ha hc hd hf

example {A C X B M T p m n d : ℕ}
    (hx : 0<X) (hb : 0<B) (hp : p.Prime)
    (hv : 2*X.factorization p ≤ B.factorization p)
    (ht : T+1=3*M) (he : 2*B+T=T*X^2+2)
    (ha : A*X+1=X*B+A) (hc : C*X+C=X*B+1)
    (hr : A^m*C^n=M^d) :
    3*m ≡ 3*n [MOD p^(X.factorization p)] :=
  centralExponentThree108 hx hb hp hv ht he ha hc hr

example {q a b X : ℕ} (hq : 1<q) (hab : a<b)
    (ho : ¬2∣q^a) (h3 : 3∣q^a) (he : 2*q^b+q^a=(q^a+2)*X^2) : False :=
  oddBase108 hq hab ho h3 he

example {B K X i j r s : ℕ} (hk : 1<K) (hkb : K<B)
    (ho : ¬2∣K) (h3 : 3∣K) (hB : 2*B+K=(K+2)*X^2)
    (h : B^i*K^j=B^r*K^s) : i=r ∧ j=s :=
  oddRank108 hk hkb ho h3 hB h

example {A C M m n d : ℕ} (ha : 1<A) (hc : 1<C)
    (hcop : A.Coprime C) (hs : ∀ p : ℕ, p.Prime → p∣A → p∣M)
    (hs' : ∀ p : ℕ, p.Prime → p∣C → p∣M)
    (hd : 0<d) (he : A^m*C^n=M^d) :
    ∃ U V : ℕ, 1<U ∧ 1<V ∧ M=U*V ∧ A^m=U^d ∧ C^n=V^d ∧
      (∀ k : ℕ, U^k≤A → U^k∣A) ∧ (∀ k : ℕ, V^k≤C → V^k∣C) ∧
      ∀ k : ℕ, M^k≤2^k*A → M^k≤2^k*C → M^k∣A*C :=
  blocks108 ha hc hcop hs hs' hd he

example {x A C M : ℕ} (hx : 6≤x) (hx3 : 3∣x+1) (h3 : M%3=1)
    (ha : 1<A) (hc : 1<C) (hcop : A.Coprime C)
    (hs : ∀ p : ℕ, p.Prime → p∣A → p∣x ∧ p∣M)
    (hs' : ∀ p : ℕ, p.Prime → p∣C → p∣x+2 ∧ p∣M)
    (hea : 2*A=2+(3*M-1)*(x+1)*(x+2)) (hec : 2*C=2+(3*M-1)*x*(x+1))
    (hr : ∃ m n d : ℕ, 0<d ∧ A^m*C^n=M^d) :
    10≤M ∧ M∣x*(x+2) ∧ M^3∣A*C ∧ (∀ k : ℕ, M^k≤2^k*C → M^k∣A*C) ∧
    12*M+40*M^2+2*M^3≤3*(x*(x+2)) :=
  seed108 hx hx3 h3 ha hc hcop hs hs' hea hec hr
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
            raise RuntimeError(f'Unexpected axioms {name} {extra}')
    print(f'PASS. {sum(n.endswith("108") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 108 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
