#!/usr/bin/env python3
"""Build a closed graph of Stage 90–114 source files and audit Stage 114.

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
roots = ['Main114']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('114')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111','112','113','114')):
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
    if n.endswith('114') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('114'):
            names += ['Stage114.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2300000

example {ι G H : Type} [Group G] [Group H] (x : ι → G) (y : ι → H) :
    verticalGroup114 x y = ⊥ ↔
      ∃ f : sourceGroup114 x →* H, ∀ a : sourceGroup114 x, ∀ b,
        ((a:G),b) ∈ jointGroup114 x y ↔ f a=b :=
  descentGroup114 x y

example {ι G H : Type} [CommGroup G] [CommGroup H] (x : ι → G) (y : ι → H) (a : G) (b : H) :
    (a,b) ∉ jointGroup114 x y ↔
      ∃ (K : Type) (_ : CommGroup K), ∃ f : G →* K, ∃ g : H →* K,
        (∀ i, f (x i)=g (y i)) ∧ f a≠g b :=
  dualGroup114 x y a b

example {ι G H : Type} [CommGroup G] [CommGroup H] [Fintype ι] (x : ι → G) (y : ι → H) (a : G) (b : H) :
    (a,b) ∈ jointGroup114 x y ↔
      ∃ e : ι → ℤ, (∏ i, (x i)^(e i)) = a ∧ (∏ i, (y i)^(e i)) = b :=
  signedGroup114 x y a b

example {ι G H : Type} [CommGroup G] [CommGroup H] [Fintype ι] [Finite G] [Finite H] (x : ι → G) (y : ι → H)
    (a : G) (b : H) (B : ι → ℕ) :
    (a,b) ∈ jointGroup114 x y ↔
      ∃ e : ι → ℕ, (∀ i, B i < e i) ∧
        (∏ i, (x i)^(e i)) = a ∧ (∏ i, (y i)^(e i)) = b :=
  positiveGroup114 x y a b B

example {ι G H : Type} [CommGroup G] [CommGroup H] [Fintype ι] [Finite G] [Finite H] (x : ι → G) (y : ι → H) (a : G) (b : H) (B : ι → ℕ) :
    (¬ ∃ e : ι → ℕ, (∀ i, B i < e i) ∧
        (∏ i, (x i)^(e i)) = a ∧ (∏ i, (y i)^(e i)) = b) ↔
      ∃ (K : Type) (_ : CommGroup K), Finite K ∧ IsCyclic K ∧
        IsPrimePow (Nat.card K) ∧
        ∃ f : G →* K, ∃ g : H →* K, (∀ i, f (x i)=g (y i)) ∧ f a≠g b :=
  mainGroup114 x y a b B

example {ι J : Type*} [Fintype ι] {G : J → Type*} [∀ j, CommGroup (G j)]
    (x : ∀ j, ι → G j) (a : ∀ j, G j) (s : Finset J) :
    (∃ e : ι → ℤ, ∀ j ∈ s, ∏ i, (x j i)^(e i) = a j) ↔
    ∀ t : Finset J, t⊆s → t.card≤Fintype.card ι+1 →
      ∃ e : ι → ℤ, ∀ j ∈ t, ∏ i, (x j i)^(e i) = a j :=
  sparse114 x a s

example {ι J : Type*} [Fintype ι] {G : J → Type*} [∀ j, CommGroup (G j)]
    [∀ j, Finite (G j)] (x : ∀ j, ι → G j) (a : ∀ j, G j) (s : Finset J) (B : ι → ℕ) :
    (∃ e : ι → ℕ, (∀ i, B i < e i) ∧ ∀ j ∈ s, ∏ i, (x j i)^(e i) = a j) ↔
      ∀ t : Finset J, t⊆s → t.card≤Fintype.card ι+1 →
        ∃ e : ι → ℕ, (∀ i, B i < e i) ∧ ∀ j ∈ t, ∏ i, (x j i)^(e i) = a j :=
  positiveSparse114 x a s B

example {ι : Type*} {J : Type} [Fintype ι] {G : J → Type}
    [∀ j, CommGroup (G j)] [∀ j, Finite (G j)]
    (x : ∀ j, ι → G j) (a : ∀ j, G j) (s : Finset J) (B : ι → ℕ) :
    (¬∃ e : ι → ℕ, (∀ i, B i < e i) ∧ ∀ j ∈ s, ∏ i, (x j i)^(e i) = a j) ↔
      ∃ t : Finset J, t⊆s ∧ t.card≤Fintype.card ι+1 ∧
        ∃ (K : Type) (_ : CommGroup K), Finite K ∧ IsCyclic K ∧
          IsPrimePow (Nat.card K) ∧ ∃ χ : (∀ j : ↥t, G j.val) →* K,
            (∀ i, χ (fun j => x j.val i)=1) ∧ χ (fun j => a j.val)≠1 :=
  certificate114 x a s B

example {ι J : Type*} [Fintype ι]
    (K : J → AddSubgroup ((ι → ℤ) × ℤ)) (s : Finset J)
    (hn : ¬∃ e : ι → ℤ, ∀ j ∈ s, (e, (1:ℤ)) ∈ K j) :
    ∃ t : Finset J, t⊆s ∧ t.card≤Fintype.card ι + 1 ∧
      ¬∃ e : ι → ℤ, ∀ j ∈ t, (e, (1:ℤ)) ∈ K j :=
  small114 K s hn

example {m : ℕ} (_hm : 0<m) (g : ℕ) (w : (ZMod m)ˣ) :
    w ∉ image114 m g ↔ obstructGroup114 g w :=
  imageGroup114 _hm g w

example {M : ℕ} (hM : 0<M) (B t : ℕ) :
    let g := t.gcd M
    let w := ZMod.unitOfCoprime (t/g) (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right t hM))
    ¬ screen114 B M t ↔ ¬supported114 B g ∨ obstructGroup114 g w :=
  screenGroup114 hM B t

example {B M t : ℕ} (hM : 0<M)
    (hB : ∀ p : ℕ, p.Prime → p∣B → p∣M) :
    screen114 B M t ↔ ∃ n : ℕ, supported114 B n ∧ n ≡ t [MOD M] :=
  exactScreen114 hM hB

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i : ℕ} (hi : i≤2) :
    target114 x u v i=num112 x y i ∧ low114 x u v i=den112 x y i ∧
    supported114 (base114 u v i) (num112 x y i) :=
  normalize114 hx hxy hs hu hv hc he hi

example {u v M x z i : ℕ} (hv : 0<v) (hx : x ≡ z [MOD v*M]) :
    low114 x u v i=low114 z u v i ∧ target114 x u v i ≡ target114 z u v i [MOD M] :=
  project114 (i:=i) hv hx

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {M z : ℕ} (hM : 0<M) (hd : pool114 u v ∣ M) (hz : x ≡ z [MOD v*M]) :
    layer114 u v M z :=
  layer114_of_match hx hxy hs hu hv hc he hM hd hz

example {B M t : ℕ} (ht : 0<t) (htM : t<M)
    (hs : screen114 B M t) (hnd : ¬t∣M) :
    ∃ p : ℕ, p.Prime ∧ p∣B ∧ p∣t.gcd M ∧ p.Coprime (M/(t.gcd M)) :=
  saturation114 ht htM hs hnd

example {B M t h : ℕ} (ht : 0<t) (htM : t<M)
    (hs : screen114 B M t) (hBM : B^h∣M) (hsize : t<2^h) :
    t∣M :=
  stop114 ht htM hs hBM hsize

example {x y u v h : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (he : v*(y-x)=u*block95 x) (hh : y+2<2^h) :
    (∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) ↔ layer114 u v ((pool114 u v)^h) x :=
  depth114 hx hxy hu hv hc hne he hh

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hm : match113 u v) : u≠v ∧ ∀ M : ℕ, 0<M → pool114 u v∣M →
      ∃ z : ℕ, z<v*M ∧ layer114 u v M z :=
  allDepth114 hu hv hc hm

example {u v x h : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hne : u≠v) (ha : candidate114 u v x h) : match113 u v :=
  recover114 hu hv hc hne ha

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) :
    match113 u v ↔ u≠v ∧ ∃ x h : ℕ, candidate114 u v x h :=
  main114 hu hv hc

example (hlog : logInput113) {u v : ℕ} (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) :
    match113 u v ↔ u≠v ∧ ∃ x : ℕ, candidate114 u v x (bits113 (2*u+v)) :=
  finite114 hlog hu hv hc

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {m : ℕ} (hm : m∣num112 x y 0*num112 x y 2) :
    let n := num112 x y 1
    let d := den112 x y 1
    u*((n-d)*(2*n+d)) ≡ (2*u+v)*n^2 [MOD m] ∧
    ((n-d)*(2*n+d)).gcd m=(2*u+v).gcd m ∧
    (¬3∣m → (n-d).gcd m=(2*u+v).gcd m) :=
  centerReverse114 hx hxy hs hu hv hc he hm

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j m : ℕ} (hi : i≤2) (hj : j≤2) (hne : i≠j) (hm : m∣num112 x y i) :
    let n := num112 x y j
    let d := den112 x y j
    let F := formReverse114 i j n d
    u*F+(if i=1 then v else 0)*n^2 ≡ (if i=1 then u else 2*u+v)*n^2 [MOD m] ∧
    F.gcd m=(if i=1 then u-v+(v-u) else 2*u+v).gcd m :=
  rowsReverse114 hx hxy hs hu hv hc he hi hj hne hm

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j k m : ℕ} (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hm : m∣num112 x y i) :
    let A := num112 x y j*num112 x y k
    let B := den112 x y j*den112 x y k
    (if i=1 then v*A ≡ u*B [MOD m] else m∣v*A+2*u*B) ∧
    ((if i=1 then 1 else 2)*(A-B)).gcd m=(if i=1 then u-v+(v-u) else 2*u+v).gcd m :=
  pairReverse114 hx hxy hs hu hv hc he hi hj hk hij hik hjk hm

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {j m : ℕ} (hj : j=0 ∨ j=2) (hm : m∣num112 x y 1) :
    let n := num112 x y j
    let d := den112 x y j
    u*(n-d)^2+v*n^2 ≡ u*n^2 [MOD m] ∧
    ((n-d)^2).gcd m=(u-v+(v-u)).gcd m :=
  innerReverse114 hx hxy hs hu hv hc he hj hm

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j m : ℕ} (hi : i+j=2) (hne : i≠j) (hm : m∣num112 x y i) :
    let n := num112 x y j
    let d := den112 x y j
    u*(2*(n-d)*(n+2*d)) ≡ (2*u+v)*n^2 [MOD m] ∧
    (2*(n-d)*(n+2*d)).gcd m=(2*u+v).gcd m :=
  outerReverse114 hx hxy hs hu hv hc he hi hne hm

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    (hdiv : num112 x y 1∣u-v+(v-u)) :
    let N := num112 x y 0 * num112 x y 2
    2*(num112 x y 1)^2<N ∧ ¬N∣2*u+v :=
  dichotomyReverse114 hx hxy hs hu hv hc he hdiv

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ i : ℕ, i≤2 ∧ ¬num112 x y i∣(if i=1 then u-v+(v-u) else 2*u+v) :=
  activeReverse114 hx hxy hs hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ i p a : ℕ, i≤2 ∧ p.Prime ∧ 0<a ∧ p^(a+1)∣num112 x y i ∧ ¬p∣u ∧
      p^a∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      ¬p^(a+1)∣(if i=1 then u-v+(v-u) else 2*u+v) :=
  powerReverse114 hx hxy hs hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ i p a : ℕ, i≤2 ∧ p.Prime ∧ 0<a ∧ p^(a+1)∣num112 x y i ∧ ¬p∣u ∧
      p^a∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      ¬p^(a+1)∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      (∀ j : ℕ, j≤2 → i≠j → num112 x y j ≡ den112 x y j [MOD u] ∧
          ¬num112 x y j ≡ den112 x y j [MOD p^(a+1)]) ∧
      ∀ j k : ℕ, j≤2 → k≤2 → i≠j → i≠k → j≠k →
        num112 x y j*num112 x y k ≡ den112 x y j*den112 x y k [MOD u] ∧
        ¬num112 x y j*num112 x y k ≡ den112 x y j*den112 x y k [MOD p^(a+1)] :=
  mainReverse114 hx hxy hs hu hv hc he

example {A B p a f : ℕ} (hp : p.Prime) (ha : 0<a)
    (hunit : ¬p∣A) (hlo : p=2 ∨ A ≡ B [MOD p]) (hhi : ¬A ≡ B [MOD p^a])
    (hf : A^f ≡ B^f [MOD p^a]) : p∣f :=
  killReverse114 hp ha hunit hlo hhi hf

example {ι G H : Type*} [Group G] [Group H]
    {p m A B : ℕ} (h : annihilatorReverse114 p m A B)
    {x : ι → G} {y : ι → H} {z : H} (hz : z ∈ verticalGroup114 x y)
    (ρ : H →* ZMod m) (hr : ρ z * (B : ZMod m) = (A : ZMod m)) :
    p∣Nat.card (verticalGroup114 x y) :=
  cardReverse114 h hz ρ hr

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ i p a : ℕ, i≤2 ∧ p.Prime ∧ 0<a ∧ p^(a+1)∣num112 x y i ∧ ¬p∣u ∧
      p^a∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      ¬p^(a+1)∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      (∀ j : ℕ, j≤2 → i≠j → num112 x y j ≡ den112 x y j [MOD u] ∧
          annihilatorReverse114 p (p^(a+1)) (num112 x y j) (den112 x y j)) ∧
      ∀ j k : ℕ, j≤2 → k≤2 → i≠j → i≠k → j≠k →
        num112 x y j*num112 x y k ≡ den112 x y j*den112 x y k [MOD u] ∧
        annihilatorReverse114 p (p^(a+1)) (num112 x y j*num112 x y k)
          (den112 x y j*den112 x y k) :=
  verticalReverse114 hx hxy hs hu hv hc he

example (n m : ℕ) :
    signMix114 (n*m) ≡ signMix114 n * signMix114 m [MOD 4] :=
  multMix114 n m

example {n d : ℕ} (hn : 0<n) (hd : 0<d)
    (h15 : n ≡ d [MOD 15]) (h4 : ¬n ≡ d [MOD 4]) :
    ∃ p : ℕ, p.Prime ∧ p∣n*d ∧ ¬p ≡ signMix114 p [MOD 4] :=
  transferMix114 hn hd h15 h4

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {z i : ℕ} (hxq : x+1=2^1*z) (hz : ¬2∣z) (huq : ¬2∣u)
    (hi : i=0 ∨ i=2) (h15 : 15∣u) :
    ∃ p : ℕ, p.Prime ∧ p∣x+i ∧ p∣v*(2*u+v) ∧ ¬p ≡ signMix114 p [MOD 4] :=
  endpointMix114 hx hxy hs hu hv hc he hxq hz huq hi h15

example {u v m r : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hle : v≤31*u) (h15 : 15∣u) (hD : u-v+(v-u)=4*m)
    (hm : Squarefree m)
    (hbad : ∀ p : ℕ, p.Prime → p∣v*(2*u+v) → p=r ∨ p ≡ signMix114 p [MOD 4]) :
    ¬ match113 u v :=
  excludeMix114 hu hv hc hle h15 hD hm hbad

example {p j u : ℕ} (hp : p.Prime) (hj : p=931+960*j)
    (hu : u=135237525+139450080*j) (hm : Squarefree (33809381+34862520*j)) :
    ¬ match113 u 1 ∧ 2*u+1=7^4*11^2*p ∧ 15∣u ∧
      u ≡ 21 [MOD 32] ∧ p ≡ 1 [MOD 15] ∧ p ≡ 3 [MOD 4] :=
  progressionMix114 hp hj hu hm

example :
    7*11^2 ≡ 1 [MOD 3] ∧ 7*11^2 ≡ 3 [MOD 4] ∧
    7^4*11 ≡ 1 [MOD 5] ∧ 7^4*11 ≡ 3 [MOD 4] ∧
    ∀ i j : ℕ, 7^i*11^j ≡ 1 [MOD 15] → ¬ 7^i*11^j ≡ 3 [MOD 4] :=
  separateMix114

example (r : ℕ) :
    ¬ (∃ i : ℕ, 7 ≡ r^i [MOD 15]) ∨ ¬ (∃ j : ℕ, 11 ≡ r^j [MOD 15]) :=
  noncyclicMix114 r

example (p a : ℕ) (hp : p.Prime) (ha : p^a∣330165) : fitsMix114 (p^a) :=
  singleMix114 p a hp ha

example : ¬ fitsMix114 15 ∧ ¬ match113 330165 1 :=
  concreteMix114

example {a m w : ℕ} (hc : m.Coprime w)
    (hm : fullMix114 a m) (hw : fullMix114 a w) : fullMix114 a (m*w) :=
  glueMix114 hc hm hw

example {p a w : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (he : a ≡ w [MOD p^2]) (hw : w ≡ 1 [MOD p]) (hh : ¬ w ≡ 1 [MOD p^2]) :
    fullMix114 a p :=
  primeMix114 hp hp2 ha he hw hh

example (n B : ℕ) :
    ∃ k : ℕ, B ≤ k ∧ 330164^k ≡ 1 [MOD 330165] ∧ 330164^k ≡ 1 [MOD 660331] ∧
      660331^n ∣ (330164^k)^2+330165*(330164^k+1) :=
  persistMix114 n B

example :
    M114=4*3*25*53951*47*21523*7*71*19*857 ∧
    (T114 0).gcd M114=7*71 ∧ (T114 1).gcd M114=4046324 ∧
    (T114 2).gcd M114=19*857 ∧ 4046324=4*47*21523 :=
  factorsSharp114

example : ∃ h : ℕ, 0<h ∧ 4046324^h ≡ T114 1 [MOD M114] :=
  centerSharp114

example : endpoints114 (M114/4) :=
  oddSharp114

example {s : ℕ} (hs : oddCoords114 s) : endpoints114 (4*s) :=
  mixSharp114 hs

example {s t : ℕ} (hs : s=4 ∨ oddCoords114 s) (ht : t=4 ∨ oddCoords114 t) :
    ∃ m : ℕ, s∣m ∧ t∣m ∧ endpoints114 m ∧ ∃ h : ℕ, 0<h ∧ 4046324^h ≡ T114 1 [MOD m] :=
  pairsSharp114 hs ht

example : (∀ i j : ℕ, ¬ 7^i*71^j ≡ T114 0 [MOD 4*3*25]) ∧
    ¬ layer114 U114 1 M114 (X114-1) :=
  tripleSharp114

example : ¬match113 U114 1 :=
  excludeSharp114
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
    print(f'PASS. {sum(n.endswith("114") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 114 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
