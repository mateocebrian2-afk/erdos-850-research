#!/usr/bin/env python3
"""Build a closed graph of Stage 90–115 source files and audit Stage 115.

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
parser.add_argument('--jobs', type=int, default=3)
parser.add_argument('--audit-only',action='store_true',
                    help='Audit an existing build on LEAN_PATH without recompilation')
args = parser.parse_args()
roots = ['Main115']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('115')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111','112','113','114','115')):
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
    if n.endswith('115') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('115'):
            names += ['Stage115.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 5888
set_option maxHeartbeats 2300000

example {u v x m : ℕ} (hm0 : 0<m)
    (h0 : poly112 x u v 0 ≡ v [MOD m]) (h2 : poly112 x u v 2 ≡ v [MOD m]) :
    let t := m/m.gcd (2*u)
    t∣x+1 ∧ poly112 x u v 1 + u ≡ v [MOD t^2] ∧
      poly112 x u v 0 + poly112 x u v 2 ≡ 2*v [MOD t^2] ∧
      poly112 x u v 0 * poly112 x u v 2 ≡ v^2 [MOD t^2] :=
  square115 hm0 h0 h2

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {m : ℕ} (hm : 0<m)
    (h0 : num112 x y 0 ≡ den112 x y 0 [MOD m])
    (h2 : num112 x y 2 ≡ den112 x y 2 [MOD m]) :
    let t := m/m.gcd (2*u)
    let Z := fun i => (v/den112 x y i)*num112 x y i
    t∣x+1 ∧ Z 1 + u ≡ v [MOD t^2] ∧ Z 0 + Z 2 ≡ 2*v [MOD t^2] ∧
      Z 0 * Z 2 ≡ v^2 [MOD t^2] :=
  squareMatch115 hx hxy hs hu hv hc he hm h0 h2

example {u v x m : ℕ} (h : ∀ i : ℕ, i≤2 → poly112 x u v i ≡ v [MOD m]) :
    m∣2*u :=
  second115 h

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {m : ℕ} (h : ∀ i : ℕ, i≤2 → num112 x y i ≡ den112 x y i [MOD m]) :
    m∣2*u :=
  common115 hx hxy hs hu hv hc he h

example {B s t r : ℕ} (hs : ¬r ≡ 1 [MOD s]) (hr : r*r ≡ 1 [MOD s])
    (h : ∀ p : ℕ, p.Prime → p∣B →
      (p ≡ 1 [MOD 3] ∧ p^t ≡ 1 [MOD s]) ∨ (p ≡ 2 [MOD 3] ∧ p^t ≡ r [MOD s])) :
    transfer115 B s 3 :=
  sign115 hs hr h

example {A B m : ℕ} (hm : Odd m) (hBA : B<A) (hco : A.Coprime m)
    (h : ∀ p : ℕ, p.Prime → p∣m → A ≡ B [MOD p]) (f : ℕ) :
    A^f ≡ B^f [MOD m] ↔ m∣f*(A-B) :=
  lteOrder115 hm hBA hco h f

example {m a b : ℕ} (he : a.gcd m=b.gcd m) (f : ℕ) :
    m∣f*a ↔ m∣f*b :=
  swapOrder115 he f

example {m a : ℕ} (hm : 0<m) (f : ℕ) :
    m∣f*a ↔ m / m.gcd a ∣ f :=
  periodOrder115 hm f

example (n : ℕ) (hn : 12≤n) :
    ∃ x : ℕ, 5∣x ∧ 4096∣x+1 ∧ 6710887∣x+2 ∧
      5^n∣poly112 x 16777217 1 0 ∧ 2^n∣poly112 x 16777217 1 1 ∧
      6710887^n∣poly112 x 16777217 1 2 :=
  crtModel115 n hn

example (n : ℕ) (hn : 12≤n) :
    ∃ x : ℕ, 53∣x ∧ 5888∣x+1 ∧ 1308247∣x+2 ∧
      53^n∣poly112 x 34668545 1 0 ∧ 34668544^n∣poly112 x 34668545 1 1 ∧
      1308247^n∣poly112 x 34668545 1 2 :=
  crtWide115 n hn

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    let n := num112 x y 1
    let d := den112 x y 1
    let N := num112 x y 0*num112 x y 2
    let F := N.gcd (n-d)
    let C := n.gcd (u-v+(v-u))
    let A := restGap115 n (u-v+(v-u))
    let B := restGap115 N (2*u+v)
    let R := restGap115 N (n-d)
    let T := R.gcd (2*n+d)
    ∃ g H : ℕ, x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧
      6≤g ∧ 0<H ∧ 0<N ∧ d<n ∧ n.Coprime N ∧
      (∀ p : ℕ, p.Prime → p∣N → p∣n-d) ∧
      F=N.gcd H ∧ C=n.gcd (g^2) ∧ R=B*T ∧
      (∀ p : ℕ, p.Prime → p∣T → p=3) ∧
      (3<T → 3∣n-d ∧ ¬9∣n-d) ∧
      u*(n+d)*g^2<2*N ∧ u^2*g^2*(H/F)<2*R ∧ u^2*(g^2/C)*(H/F)<4*A*B :=
  dataGap115 hx hxy hs hu hv hc he

example {A B m : ℕ} (h4 : 4∣A-B) (hBA : B<A) (hco : A.Coprime m)
    (h : ∀ p : ℕ, p.Prime → p∣m → A ≡ B [MOD p]) (f : ℕ) :
    A^f ≡ B^f [MOD m] ↔ m∣f*(A-B) :=
  evenOrder115 h4 hBA hco h f

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j m : ℕ} [NeZero m] (hi : i≤2) (hj : j≤2) (hne : i≠j)
    (hm : m∣num112 x y i) (ho : goodOrder115 m x y j) :
    let A := num112 x y j
    let B := den112 x y j
    let g := m.gcd (y-x)
    (∃ z : (ZMod m)ˣ, unitOrder115 z A B) ∧
    ∀ z : (ZMod m)ˣ, unitOrder115 z A B →
      principalOrder115 g z ∧ (∀ f : ℕ, z^f=1 ↔ m/g∣f) ∧
      ∀ w : (ZMod m)ˣ, principalOrder115 g w ↔ ∃ e : ℕ, e<m/g ∧ z^e=w :=
  exactOrder115 hx hxy hs hu hv hc he hi hj hne hm ho

example {j e a b : ℕ} (he : 0<e) (ha : 0<a) :
    (34668544^j*2^e)^a ≠ (34668544:ℕ)^b :=
  independent115 (j:=j) (b:=b) he ha

example {h j : ℕ} (hj : h≤j) :
    ∃ e : ℕ, 0<e ∧ 34668544^j*2^e ≡ 34668544^j [MOD (pool114 34668545 1)^h] :=
  shift115 hj

example (h B : ℕ) (hh : 0<h) :
    let M := (pool114 34668545 1)^h
    ∃ x i j k e : ℕ, B ≤ i ∧ B≤j ∧ B≤k ∧ 0<e ∧
      53^i ≡ poly112 x 34668545 1 0 [MOD M] ∧
      34668544^j*2^e ≡ poly112 x 34668545 1 1 [MOD M] ∧
      1308247^k ≡ poly112 x 34668545 1 2 [MOD M] ∧
      (∀ a b : ℕ, 0<a → (34668544^j*2^e)^a ≠ 34668544^b) ∧
      layer114 34668545 1 M x :=
  wideIndependent115 h B hh

example {n d N B : ℕ} (hN : 0<N) (hdn : d<n)
    (hnN : n.Coprime N)
    (hp : ∀ p : ℕ, p.Prime → p∣N → p∣n-d)
    (hB : restGap115 N (n-d) = B*((restGap115 N (n-d)).gcd (2*n+d))) :
    let R := restGap115 N (n-d)
    ∃ k : ℕ, 0<k ∧ (∀ f : ℕ, n^f ≡ d^f [MOD N] ↔ k∣f) ∧
      R=Nat.lcm B k ∧ (Odd N ∨ 4∣n-d → k=R) ∧ R∣k*(n+d) :=
  joinGap115 hN hdn hnN hp hB

example : fullMix114 (5^858993408) 115292167640554496 :=
  leftModel115

example : fullMix114 (53^4662588744) 33381294713092640 :=
  leftWide115

example {a b w : ℕ} (ha : 0<a) (hb : 2≤b)
    (he : a ≡ w [MOD 2^(b+1)]) (hw : w ≡ 1 [MOD 2^b])
    (hh : ¬ w ≡ 1 [MOD 2^(b+1)]) : fullMix114 a (2^b) :=
  twoModel115 ha hb he hw hh

example {a k m t : ℕ} (hk : 0<k) (hm : 0<m)
    (h : fullMix114 (a^k) m) (ht : t ≡ 1 [MOD m]) (n B : ℕ) :
    ∃ i : ℕ, B ≤ i ∧ a^i ≡ t [MOD m^n] :=
  matchModel115 hk hm h ht n B

example {u : ℕ} (hu : u=16777217 ∨ u=34668545) :
    let P := pool114 u 1
    (∀ M : ℕ, P∣M → supported114 P M → ∃ x : ℕ, layer114 u 1 M x) ∧
    (∀ h : ℕ, 0<h → ∃ x : ℕ, layer114 u 1 (P^h) x) ∧
    (∀ M x : ℕ, 0<M → P∣M → 3∣M → ¬layer114 u 1 M x) ∧
    ¬ match113 u 1 :=
  main115 hu

example {u x h : ℕ} (hu : u=16777217 ∨ u=34668545) (hx : 0<x)
    (hl : layer114 u 1 ((pool114 u 1)^h) x) :
    2^h ≤ x+u*block95 x+2 :=
  escape115 hu hx hl

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    let n := num112 x y 1
    let d := den112 x y 1
    let N := num112 x y 0*num112 x y 2
    let F := N.gcd (n-d)
    let C := n.gcd (u-v+(v-u))
    let A := restGap115 n (u-v+(v-u))
    let B := restGap115 N (2*u+v)
    let R := restGap115 N (n-d)
    ∃ k g H : ℕ, 0<k ∧ (∀ f : ℕ, n^f ≡ d^f [MOD N] ↔ k∣f) ∧
      R=Nat.lcm B k ∧ (Odd N ∨ 4∣n-d → k=R) ∧
      x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ 6≤g ∧
      18*u^2<R ∧ (¬3∣n-d ∨ 9∣n-d → 6*u^2<B) ∧
      u^2*g^2*(H/F)<2*R ∧
      u^2*(g^2/C)*(H/F)<4*A*B ∧ u^2*(g^2/C)*(H/F)<2*A*k :=
  mainGap115 hx hxy hs hu hv hc he

example {a k m t : ℕ} (hk : 0<k) (hm : 0<m) (hc : a.Coprime m)
    (hp : pool114 16777217 1 ∣ (a*m)^24)
    (h : fullMix114 (a^k) m) (ht : t ≡ 1 [MOD m]) (n B : ℕ)
    (he : a^(24*(n+1))∣t) :
    ∃ i : ℕ, B ≤ i ∧ a^i ≡ t [MOD (pool114 16777217 1)^n] :=
  combineModel115 hk hm hc hp h ht n B he

example (n B : ℕ) :
    ∃ x i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
      5^i ≡ poly112 x 16777217 1 0 [MOD (pool114 16777217 1)^n] ∧
      2^j ≡ poly112 x 16777217 1 1 [MOD (pool114 16777217 1)^n] ∧
      6710887^k ≡ poly112 x 16777217 1 2 [MOD (pool114 16777217 1)^n] ∧
      5∣x ∧ 2∣x+1 ∧ 6710887∣x+2 :=
  mainModel115 n B

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j k m : ℕ} [NeZero m] (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hm : m∣num112 x y i) (ho : Odd m)
    {z w : (ZMod m)ˣ} (hz : unitOrder115 z (num112 x y j) (den112 x y j))
    (hw : unitOrder115 w (num112 x y k) (den112 x y k)) :
    let L := m/m.gcd (y-x)
    let R := m/m.gcd (base114 u v i)
    ∃ e : ℕ, e<L ∧ e.Coprime L ∧ z^e=w ∧ L/L.gcd (e+1)=R ∧
      ∀ f : ℕ, (z*w)^f=1 ↔ R∣f :=
  mainOrder115 hx hxy hs hu hv hc he hi hj hk hij hik hjk hm ho hz hw

example {a k m t : ℕ} (hk : 0<k) (hm : 0<m) (hc : a.Coprime m)
    (hp : pool114 34668545 1 ∣ (a*m)^24)
    (h : fullMix114 (a^k) m) (ht : t ≡ 1 [MOD m]) (n B : ℕ)
    (he : a^(24*(n+1))∣t) :
    ∃ i : ℕ, B ≤ i ∧ a^i ≡ t [MOD (pool114 34668545 1)^n] :=
  combineWide115 hk hm hc hp h ht n B he

example (n B : ℕ) :
    ∃ x i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
      53^i ≡ poly112 x 34668545 1 0 [MOD (pool114 34668545 1)^n] ∧
      34668544^j ≡ poly112 x 34668545 1 1 [MOD (pool114 34668545 1)^n] ∧
      1308247^k ≡ poly112 x 34668545 1 2 [MOD (pool114 34668545 1)^n] ∧
      53∣x ∧ 5888∣x+1 ∧ 1308247∣x+2 :=
  mainWide115 n B

example : fullMix114 (2^53687088) 562950037307395 :=
  midModel115

example : fullMix114 (34668544^11338132) 2403816059502595 :=
  midWide115

example (x u i : ℕ) : target114 x u 1 i=poly112 x u 1 i :=
  targetOne115 x u i

example {x u M : ℕ} (hM : 0<M) (hd : pool114 u 1∣M)
    (r : ℕ → ℕ) (hr : ∀ i : ℕ, i≤2 →
      1<r i ∧ supported114 (base114 u 1 i) (r i) ∧
      r i ≡ poly112 x u 1 i [MOD M] ∧ (∀ p : ℕ, p.Prime → p∣r i → p∣x+i))
    (hpair : ∀ i j : ℕ, i≤2 → j≤2 → i≠j → (r i).Coprime (r j)) :
    layer114 u 1 M x :=
  pass115 hM hd r hr hpair

example {u M x p q r i j k : ℕ} (hM : 0<M) (hd : pool114 u 1∣M)
    (hu : 1≤u) (hp : 1<p) (hq : 1<q) (hr : 1<r)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (hpe : p∣2*u+1) (hqd : q∣u-1) (hre : r∣2*u+1)
    (hp0 : p∣x) (hq1 : q∣(x+1)^2) (hr2 : r∣x+2)
    (hi : 0 < i) (hj : 0<j) (hk : 0<k)
    (h0 : p^i ≡ poly112 x u 1 0 [MOD M])
    (h1 : q^j ≡ poly112 x u 1 1 [MOD M])
    (h2 : r^k ≡ poly112 x u 1 2 [MOD M]) :
    layer114 u 1 M x :=
  powerPass115 hM hd hu hp hq hr hpq hpr hqr hpe hqd hre hp0 hq1 hr2 hi hj hk h0 h1 h2

example {n d N : ℕ} (hN : 0<N) (hdn : d<n)
    (hnN : n.Coprime N)
    (hp : ∀ p : ℕ, p.Prime → p∣N → p∣n-d) (f : ℕ) :
    let R := restGap115 N (n-d)
    (Odd N ∨ 4∣n-d → (n^f ≡ d^f [MOD N] ↔ R∣f)) ∧
    (n^f ≡ d^f [MOD N] → R∣f*(n+d)) ∧
    (R∣f → n^f ≡ d^f [MOD N]) :=
  periodGap115 hN hdn hnN hp f

example {M : ℕ} (hM : 0<M) (hd : pool114 16777217 1∣M)
    (hs : supported114 (pool114 16777217 1) M) :
    ∃ x : ℕ, layer114 16777217 1 M x :=
  passModel115 hM hd hs

example {M : ℕ} (hM : 0<M) (hd : pool114 34668545 1∣M)
    (hs : supported114 (pool114 34668545 1) M) :
    ∃ x : ℕ, layer114 34668545 1 M x :=
  passWide115 hM hd hs

example {u M x : ℕ} (hu : u=16777217 ∨ u=34668545)
    (hM : 0<M) (hd : pool114 u 1∣M) (hm : 3∣M) : ¬layer114 u 1 M x :=
  rejected115 (x:=x) hu hM hd hm

example {u M : ℕ} (hu : u=16777217 ∨ u=34668545) (hd : pool114 u 1∣M)
    (hs : supported114 (3*pool114 u 1) M) :
    (∃ x : ℕ, layer114 u 1 M x) ↔ ¬3∣M :=
  classify115 hu hd hs

example {p s t r : ℕ} (hp : p.Prime)
    (hs : ¬r ≡ 1 [MOD s]) (hr : r*r ≡ 1 [MOD s])
    (h : (p ≡ 1 [MOD 3] ∧ p^t ≡ 1 [MOD s]) ∨ (p ≡ 2 [MOD 3] ∧ p^t ≡ r [MOD s])) :
    transfer115 p s 3 :=
  primeSign115 hp hs hr h

example {u s p q M x : ℕ} (hs : s∣u) (h3 : ¬3∣2*u)
    (hpp : p.Prime) (hqq : q.Prime) (he : 2*u+1=p*q)
    (hp : transfer115 p s 3) (hq : transfer115 q s 3)
    (hD : transfer115 (u-1+(1-u)) s 3)
    (hM : 0<M) (hd : pool114 u 1∣M) (hm : 3∣M) :
    ¬layer114 u 1 M x :=
  reject115 (x:=x) hs h3 hpp hqq he hp hq hD hM hd hm

example {M x : ℕ} (hM : 0<M) (hd : pool114 16777217 1∣M) (hm : 3∣M) :
    ¬layer114 16777217 1 M x :=
  rejectModel115 (x:=x) hM hd hm

example {M x : ℕ} (hM : 0<M) (hd : pool114 34668545 1∣M) (hm : 3∣M) :
    ¬layer114 34668545 1 M x :=
  rejectWide115 (x:=x) hM hd hm

example : fullMix114 (6710887^5376) 171798702080 :=
  rightModel115

example : fullMix114 (1308247^277992) 2704701206720 :=
  rightWide115

example {a d p c : ℕ} (h0 : p∣adjacentModel115 d a)
    (h1 : p∣1+c*16777217*(2*(a+d)+1)) (h : ℕ) :
    ∃ x : ℕ, x ≡ a [MOD p] ∧ p^h∣adjacentModel115 d x :=
  rootModel115 h0 h1 h

example (h : ℕ) :
    ∃ x : ℕ, 4096∣x+1 ∧ 2^h∣16777217*(x*(x+2))+1 :=
  binaryModel115 h

example {a d p c : ℕ} (h0 : p∣adjacentWide115 d a)
    (h1 : p∣1+c*34668545*(2*(a+d)+1)) (h : ℕ) :
    ∃ x : ℕ, x ≡ a [MOD p] ∧ p^h∣adjacentWide115 d x :=
  rootWide115 h0 h1 h

example (h : ℕ) :
    ∃ x : ℕ, 5888∣x+1 ∧ 34668544^h∣34668545*(x*(x+2))+1 :=
  binaryWide115 h

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j m : ℕ} (hi : i≤2) (hj : j≤2) (hne : i≠j) (hm : m∣num112 x y i) (ho : Odd m) :
    let A := num112 x y j
    let B := den112 x y j
    (A-B).gcd m=(y-x).gcd m ∧
    ∀ f : ℕ, A^f ≡ B^f [MOD m] ↔ m∣f*(y-x) :=
  rowOrder115 hx hxy hs hu hv hc he hi hj hne hm ho

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j k m : ℕ} (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hm : m∣num112 x y i) (ho : Odd m) (f : ℕ) :
    (num112 x y j*num112 x y k)^f ≡ (den112 x y j*den112 x y k)^f [MOD m] ↔
      m∣f*base114 u v i :=
  pairOrder115 hx hxy hs hu hv hc he hi hj hk hij hik hjk hm ho f

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j k m : ℕ} [NeZero m] (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hm : m∣num112 x y i)
    (hj' : goodOrder115 m x y j) (hk' : goodOrder115 m x y k)
    {z w : (ZMod m)ˣ} (hz : unitOrder115 z (num112 x y j) (den112 x y j))
    (hw : unitOrder115 w (num112 x y k) (den112 x y k)) :
    let g := m.gcd (y-x)
    (∃ e : ℕ, e<m/g ∧ e.Coprime (m/g) ∧ z^e=w) ∧
    ∀ V : Subgroup (ZMod m)ˣ, (z∈V ↔ w∈V) ∧ (z∈V ↔ z∈V ∧ w∈V ∧ z*w∈V) :=
  sameOrder115 hx hxy hs hu hv hc he hi hj hk hij hik hm hj' hk' hz hw

example {m g : ℕ} [NeZero m] (hg : g∣m)
    (z : (ZMod m)ˣ) (hz : principalOrder115 g z)
    (ho : ∀ f : ℕ, z^f=1 ↔ m/g∣f) (w : (ZMod m)ˣ) :
    principalOrder115 g w ↔ ∃ e : ℕ, e<m/g ∧ z^e=w :=
  saturatedOrder115 hg z hz ho w

example {n d u N g H E D T : ℕ} (hN : 0<N) (hu : 0<u)
    (hd : 0<d) (_hH : 0<H) (hg : 0<g)
    (en : n=d+u*H) (eq : u*(n+d)*g^2<2*N)
    (hF : N.gcd (n-d)=N.gcd H) (hT : N.gcd E=N.gcd H*T)
    (hT' : T∣2*n+d) (hC : n.gcd D=n.gcd (g^2)) :
    let F := N.gcd H
    let C := n.gcd D
    let A := restGap115 n D
    let B := restGap115 N E
    let R := restGap115 N (n-d)
    R=B*T ∧ u^2*g^2*(H/F)<2*R ∧
    u^2*(g^2/C)*(H/F)<4*A*B :=
  sizeGap115 hN hu hd _hH hg en eq hF hT hT' hC

example {n d N : ℕ} (hn : d<n) (hN : 0<N)
    (hcn : n.Coprime N)
    (hs : ∀ p : ℕ, p.Prime → p∣N → p∣n-d) :
    let F := N.gcd (n-d)
    let T := (restGap115 N (n-d)).gcd (2*n+d)
    N.gcd ((n-d)*(2*n+d))=F*T ∧
    (∀ p : ℕ, p.Prime → p∣T → p=3) ∧
    (3<T → 3∣n-d ∧ ¬9∣n-d) :=
  stripGap115 hn hN hcn hs

example {u m s p q M x : ℕ} (hM : 0<M) (hd : pool114 u 1∣M)
    (hs : s∣u) (hm : m∣M)
    (hE : ∀ l : ℕ, l.Prime → l∣2*u+1 → l=p ∨ l=q)
    (hp : transfer115 p s m) (hq : transfer115 q s m)
    (hD : transfer115 (u-1+(1-u)) s m)
    (hl : layer114 u 1 M x) : m∣2*u :=
  transmit115 hM hd hs hm hE hp hq hD hl

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    (hunit : (den112 x y 0*den112 x y 2).Coprime (num112 x y 0*num112 x y 2)) :
    let n := num112 x y 1
    let d := den112 x y 1
    let N := num112 x y 0*num112 x y 2
    let R := restGap115 N (n-d)
    18*u^2<R ∧ (∀ f : ℕ, n^f ≡ d^f [MOD N] ↔ R∣f) :=
  unitGap115 hx hxy hs hu hv hc he hunit

example {m A B : ℕ} (ha : A.Coprime m) (hb : B.Coprime m) :
    ∃ z : (ZMod m)ˣ, unitOrder115 z A B :=
  ratioOrder115 ha hb

example {m A B : ℕ} [NeZero m]
    (hBA : B<A) (hb : B.Coprime m) {z : (ZMod m)ˣ} (hz : unitOrder115 z A B) :
    principalOrder115 (m.gcd (A-B)) z ∧
    ∀ f : ℕ, z^f=1 ↔ A^f ≡ B^f [MOD m] :=
  unitsOrder115 hBA hb hz

example {m A B : ℕ} [NeZero m]
    (hBA : B<A) (hb : B.Coprime m) {z : (ZMod m)ˣ} (hz : unitOrder115 z A B)
    (ht : ∀ f : ℕ, A^f ≡ B^f [MOD m] ↔ m∣f*(A-B)) :
    ∀ w : (ZMod m)ˣ, principalOrder115 (m.gcd (A-B)) w ↔
      ∃ e : ℕ, e<m/m.gcd (A-B) ∧ z^e=w :=
  principalImageOrder115 hBA hb hz ht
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
    print(f'PASS. {sum(n.endswith("115") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 115 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
