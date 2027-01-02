#!/usr/bin/env python3
"""Build a closed graph of Stage 90–119 source files and audit Stage 119.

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
roots = ['Main119']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('119')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111','112','113','114','115','116','117','118','119')):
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
    if n.endswith('119') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('119'):
            names += ['Stage119.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118 Stage119 Filter Polynomial']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 5888
set_option maxHeartbeats 2300000

example {u v z L : ℕ} {f : triple116 u v}
    {S : primes118} {c d : values118} {E : ℕ → exps118}
    (h : seedProfile118 f S c d E z)
    (he : ∀ p k : ℕ, p.Prime → curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)))
    (hL : 0<L) : localDescent119 u v S (fun i => c i*d i) E L :=
  localBothDescent119 h he hL

example {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f) (hs : survives118 f) :
    match113 u v ∨ ∃ S a E, family118 u v S a ∧
      ∀ L : ℕ, 0<L → strideDescent119 u v a∣L →
        localDescent119 u v S a E L ∧
        ∀ e, followsDescent119 S E L e → exactDescent119 u S a e → ¬conicDescent119 u v S a e :=
  alternativeDescent119 hu hv hc hne hf hs

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) :
    sameUnique119 X Y 0 0 ∨ sameUnique119 X Y 0 2 :=
  choiceUnique119 hd hw hc

example {u v : ℕ} (X : FamilyUnique119 u v) (p : ℕ) :
    supported114 (pool114 u v) (prodUnique119 X p) :=
  prodSupportUnique119 X p

example {u v L p : ℕ} (X : FamilyUnique119 u v) (hp : 0<p)
    (hl : 0<L) (hd : L∣p.totient) (q : ℕ) :
    (prodUnique119 X p).factorization q ≡ sumUnique119 X L q [MOD L] :=
  prodSigUnique119 X hp hl hd q

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) : sameUnique119 X Y 1 1 :=
  centralUnique119 hd hw hc

example {u v : ℕ} {X Y : FamilyUnique119 u v} {i j : Fin 3}
    (hs : sameUnique119 X Y i j) {q : ℕ} (hq : q ∈ (pool114 u v).primeFactors)
    (ha : q ∉ X.S i) (hb : q ∉ Y.S j) (M : ℕ) :
    (valUnique119 X M i).factorization q=(valUnique119 Y M j).factorization q :=
  orderUnique119 hs hq ha hb M

example {u v : ℕ} {X Y : FamilyUnique119 u v} {i j : Fin 3}
    (hP : 0<pool114 u v) (hs : sameUnique119 X Y i j)
    (M : ℕ) (hm : 0<M)
    (h : ∀ q : ℕ, q∣M → (q ∈ X.S i ↔ q ∈ Y.S j)) :
    valUnique119 X M i ≡ valUnique119 Y M j [MOD M] :=
  agreeUnique119 hP hs M hm h

example {K : Type*} [CommRing K] {a b c u v : K}
    (hs : a+c = 2*b+2*u) (hp : a*c=b^2+u*b+u*v) :
    conic119 (-2*u) u (u*v) a b = 0 ∧
    conic119 (-2*u) u (u*v) c b = 0 ∧
    conic119 (-2*u) (-2*u) (4*u*v) a c = 0 :=
  pairs119 hs hp

example {K : Type*} [CommRing K] {A B D x y : K}
    (hq : conic119 A B D x y = 0) :
    (x-y)^2 - B*(x-y) + D = -(A+B)*x ∧
    (x-y)^2 + A*(x-y) + D = -(A+B)*y :=
  param119 hq

example {K : Type*} [Field K] (B D : K) : (par119 B D).natDegree = 2 :=
  degPar119 B D

example {K : Type*} [Field K] {F : K[X]} {n : ℕ}
    (hd : F.natDegree = n) (hn : 0<n) :
    ∃ T : Finset K, T.card ≤ n ∧ ∀ x : K, F.eval x = 0 → x∈T :=
  rootCount119 hd hn

example {a b R : ℕ} (hs : Squarefree R)
    (h : ∀ q ∈ R.primeFactors, a ≡ b [MOD q]) : a ≡ b [MOD R] :=
  gather119 hs h

example {s r a b : ℕ} (hr : r.Prime) (hs : s.Coprime r)
    (h : a ≡ b [MOD r-1]) : s^a ≡ s^b [MOD r] :=
  euler119 hr hs h

example {D a b K R r : ℕ} {e : ℕ → ℕ} (he : compatibleProfile118 e)
    (hr : r.Prime) (hs : Squarefree R) (hd : R∣r-1) (hm : r-1∣K*R)
    (h : ∀ q ∈ R.primeFactors, D*e q+b ≡ a [MOD q]) :
    K*(D*e (r-1)+b) ≡ K*a [MOD r-1] :=
  digit119 he hr hs hd hm h

example {u v : ℕ} {X Y : FamilyUnique119 u v}
    (hs : X.S=Y.S)
    (ha : ∀ i : Fin 3, X.c i*X.d i=Y.c i*Y.d i)
    (L : ℕ) (hl : 0<L) (i : Fin 3) (q : ℕ) (hq : q ∈ X.S i)
    (he : sigUnique119 X L i q ≡ sigUnique119 Y L i q [MOD L]) :
    X.E L i q=Y.E L i q :=
  sameExpUnique119 hs ha L hl i q hq he

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hP : 0<pool114 u v) (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) (hs : X.S=Y.S)
    (ha : ∀ i : Fin 3, X.c i*X.d i=Y.c i*Y.d i) :
    ∀ L : ℕ, 0<L → ∀ i : Fin 3, ∀ q ∈ X.S i, X.E L i q=Y.E L i q :=
  exponentsUnique119 hP hd hw hc hs ha

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hP : 0<pool114 u v) (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) (hs : X.S=Y.S)
    (ha : ∀ i : Fin 3, X.c i*X.d i=Y.c i*Y.d i) :
    ∀ M : ℕ, 0<M → ∀ i : Fin 3, valUnique119 X M i=valUnique119 Y M i :=
  valuesUnique119 hP hd hw hc hs ha

example {u v : ℕ} (X : FamilyUnique119 u v) (M : ℕ) (i : Fin 3) (q : ℕ) :
    (valUnique119 X M i).factorization q = (X.c i*X.d i).factorization q +
      if q ∈ X.S i then X.E M.totient i q + M*M.totient else 0 :=
  valFactUnique119 X M i q

example {u v L M : ℕ} (X : FamilyUnique119 u v) (hm : 0<M)
    (hl : 0<L) (hd : L∣M.totient) (i : Fin 3) (q : ℕ) :
    (valUnique119 X M i).factorization q ≡ sigUnique119 X L i q [MOD L] :=
  sigValUnique119 X hm hl hd i q

example {u v : ℕ} {X Y : FamilyUnique119 u v} {i j : Fin 3}
    (h : ¬sameUnique119 X Y i j) :
    ∃ L : ℕ, 0<L ∧ ∀ N : ℕ, 0<N → L∣N → ∀ t : ℕ, 0<t → N∣t →
      ∃ q ∈ (pool114 u v).primeFactors,
        ¬sigUnique119 X t i q ≡ sigUnique119 Y t j q [MOD N] :=
  unequalUnique119 h

example {S : Finset ℕ} {a r N : ℕ} {e : ℕ → ℕ → ℕ}
    (hr : r.Prime) (hn : 0<N) (hd : N∣r-1)
    (hc : ∀ s ∈ S, compatibleProfile118 (fun m => e m s)) :
    ∃ k : ℕ, a*mon118 S (e (r-1)) = a*mon118 S (e N)*k^N :=
  cosetFactor119 hr hn hd hc

example {S : Finset ℕ} {c D K R r : ℕ} {a b : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    (hr : r.Prime) (hs : Squarefree R) (hd : R∣r-1) (hm : r-1∣K*R)
    (hu : ∀ s ∈ S, s.Coprime r) (hc : ∀ s ∈ S, compatibleProfile118 (fun m => e m s))
    (h : ∀ s ∈ S, ∀ q ∈ R.primeFactors, D*e q s+b s ≡ a s [MOD q]) :
    ((c*mon118 S (e (r-1)))^D*mon118 S b)^K ≡ (c^D*mon118 S a)^K [MOD r] :=
  favorable119 hr hs hd hm hu hc h

example {u v : ℕ} (X : FamilyUnique119 u v)
    (hP : 0<pool114 u v) (i : Fin 3) {q : ℕ} (hq : q ∈ X.S i) :
    q ∈ (pool114 u v).primeFactors :=
  locateUnique119 X hP i hq

example {u v p r : ℕ} {X Y : FamilyUnique119 u v} {i j : Fin 3}
    (hP : 0<pool114 u v) (hs : sameUnique119 X Y i j)
    (hp : 0<p) (hr : r ∈ X.S i) (hi : irrational118 p (fun L => X.E L i r)) :
    r ∈ Y.S j :=
  followUnique119 hP hs hp hr hi

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hh : centerUnique119 X Y W)
    (hs : ∀ q ∈ X.S 0, q ∉ Y.S 2)
    {Z : ℕ → ℕ} (he : periodicData118 (u:=u) (v:=v) X.S X.c X.d Z X.E) :
    ∀ i : Fin 3, sameUnique119 X Y i i :=
  fixedUnique119 hv hc hne hP hd hw hh hs he

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hh : centerUnique119 X Y W) (hs : X.S=Y.S)
    {Z : ℕ → ℕ} (he : periodicData118 (u:=u) (v:=v) X.S X.c X.d Z X.E) :
    ∀ M : ℕ, 0<M → ∀ i : Fin 3, valUnique119 X M i ≡ valUnique119 Y M i [MOD M] :=
  allUnique119 hv hc hne hP hd hw hh hs he

example {S : primes118} (hs : disjoint118 S) (a : values118)
    (e : signedExps118) (i : Fin 3) :
    signedTerm118 S a e i * denDescent119 S e i = term118 S a (posDescent119 e) i :=
  fractionDescent119 hs a e i

example {u : ℕ} {S : primes118} {a : values118} {e : signedExps118}
    (hs : disjoint118 S) (he : exactDescent119 u S a e) :
    let X := term118 S a (posDescent119 e)
    let Y := denDescent119 S e
    X 0*(Y 1*Y 2) + X 2*(Y 0*Y 1) = 2*(X 1*(Y 0*Y 2)) + 2*u*(Y 0*Y 1*Y 2) :=
  clearDescent119 hs he

example {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f) (hr : rigidity119 u v) :
    survives118 f ↔ residual119 f :=
  residualIff119 hu hv hc hne hf hr

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hr : rigidity119 u v) :
    (∃ W, obstruction118 u v W) ↔
      ¬∃ f : triple116 u v, anchors116 u v f ∧ residual119 f :=
  main119 hu hv hc hne hr

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (a : values118) : 0<strideDescent119 u v a :=
  stridePositiveDescent119 hu hv hne a

example {u v z L : ℕ} {f : triple116 u v}
    {S : primes118} {c d : values118} {E : ℕ → exps118} {e : signedExps118}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (h : seedProfile118 f S c d E z) (hs : disjoint118 S)
    (hl : allShifts118 u S (fun i => c i*d i) E)
    (hL : 0<L) (hd : strideDescent119 u v (fun i => c i*d i)∣L)
    (hr : followsDescent119 S E L e)
    (he : exactDescent119 u S (fun i => c i*d i) e)
    (hq : conicDescent119 u v S (fun i => c i*d i) e) :
    match113 u v :=
  mainDescent119 hu hv hc hne h hs hl hL hd hr he hq

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hh : centerUnique119 X Y W) (hs : X.S=Y.S)
    {Z T : ℕ → ℕ} (he : periodicData118 (u:=u) (v:=v) X.S X.c X.d Z X.E)
    (ht : periodicData118 (u:=u) (v:=v) Y.S Y.c Y.d T Y.E) :
    ∀ M : ℕ, 0<M → Z M=T M :=
  mainUnique119 hu hv hc hne hP hd hw hh hs he ht

example {K : Type*} [Field K] (A B D s t : K) (hD : D≠0) :
    (mirror119 A B D s t).natDegree = 8 :=
  degMirror119 A B D s t hD

example {K : Type*} [Field K] {A B D x y w z : K}
    (h : conic119 A B D x y = 0) (hc : conic119 A B D w z = 0) :
    (mirror119 A B D (w*x) (z*y)).eval (x-y) = 0 :=
  mirrorRoot119 h hc

example {A B D : ℂ} (ha : star A = A) (hb : star B = B) (hd : star D = D)
    (hD : D≠0) (s t : ℝ) :
    ∃ T : Finset ℂ, T.card ≤ 8 ∧ ∀ x y : ℂ, conic119 A B D x y = 0 →
      ‖x‖ = s → ‖y‖ = t → x-y ∈ T :=
  mirror119_bound ha hb hd hD s t

example {u v L N : ℕ} (X : FamilyUnique119 u v)
    (hl : 0<L) (hn : 0<N) (hd : L∣N) (i : Fin 3) (q : ℕ) :
    sigUnique119 X N i q ≡ sigUnique119 X L i q [MOD L] :=
  compatUnique119 X hl hn hd i q

example {u v : ℕ} (X : FamilyUnique119 u v) (M : ℕ) (i : Fin 3) :
    supported114 (pool114 u v) (valUnique119 X M i) :=
  supportUnique119 X M i

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) (L : ℕ) (hl : 0<L)
    (q : ℕ) (hq : q ∈ (pool114 u v).primeFactors) :
    sumUnique119 X L q ≡ sumUnique119 Y L q [MOD L] :=
  totalsUnique119 hd hw hc L hl q hq

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) :
    (sameUnique119 X Y 0 0 ∧ sameUnique119 X Y 2 2) ∨
    (sameUnique119 X Y 0 2 ∧ sameUnique119 X Y 2 0) :=
  orientUnique119 hd hw hc

example {u v p : ℕ} (X Y : FamilyUnique119 u v)
    (hp : p.Prime) (ho : ¬p∣2)
    (he : valUnique119 X p 1 ≡ valUnique119 Y p 1 [MOD p]) :
    valUnique119 X p 0 * valUnique119 X p 2 ≡
      valUnique119 Y p 0 * valUnique119 Y p 2 [MOD p] ∧
    ((valUnique119 X p 0 ≡ valUnique119 Y p 0 [MOD p] ∧
      valUnique119 X p 2 ≡ valUnique119 Y p 2 [MOD p]) ∨
     (valUnique119 X p 0 ≡ valUnique119 Y p 2 [MOD p] ∧
      valUnique119 X p 2 ≡ valUnique119 Y p 0 [MOD p])) :=
  pairUnique119 X Y hp ho he

example {u h B L : ℕ} {S : primes118} {a : values118}
    {E : ℕ → exps118} {e : signedExps118}
    (hs : disjoint118 S) (ha : ∀ i, 0<a i) (hB : 0<B)
    (hh : largeDescent119 S a h B) (hL : 0<L)
    (hd : ∀ i, ∀ p ∈ S i, (p^h).totient∣L)
    (hc : ∀ i p, compatibleProfile118 (fun m => E m i p))
    (hl : allShifts118 u S a E) (he : exactDescent119 u S a e)
    (hr : followsDescent119 S E L e) :
    ∀ i, ∀ p ∈ S i, (B:ℤ) ≤ e i p :=
  positiveDescent119 hs ha hB hh hL hd hc hl he hr

example {S : primes118} {a : values118} {e : signedExps118}
    (he : ∀ i, ∀ p ∈ S i, 0 ≤ e i p) (i : Fin 3) :
    signedTerm118 S a e i = (term118 S a (posDescent119 e) i : ℚ) :=
  termDescent119 he i

example {K : Type*} [Field K] [Algebra ℚ K] {x : K}
    (h : radical119 x) (σ τ : K →ₐ[ℚ] ℂ) : ‖σ x‖ = ‖τ x‖ :=
  absolute119 h σ τ

example {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {A B D : ℚ} {x y : K} (hD : D≠0)
    (h : conic119 (algebraMap ℚ K A) (algebraMap ℚ K B) (algebraMap ℚ K D) x y = 0)
    (hx : radical119 x) (hy : radical119 y) (hg : Algebra.adjoin ℚ ({x-y} : Set K) = ⊤) :
    Module.finrank ℚ K ≤ 8 :=
  radicalDegree119 hD h hx hy hg

example {u v z : ℕ} {f : triple116 u v}
    {S : primes118} {c d : values118} {E : ℕ → exps118} {y : exps118}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (h : seedProfile118 f S c d E z)
    (hs : ∀ i, term118 S (fun j => c j*d j) y i ≡ valueProfile118 S c d E (2*u*(v*pool114 u v)) i
      [MOD 2*u*(v*pool114 u v)])
    (he : ∀ M, curveProfile118 u v M (term118 S (fun j => c j*d j) y)) :
    match113 u v :=
  recoverDescent119 hu hv hc hne h hs he

example {u v : ℕ} {X Y : FamilyUnique119 u v}
    (hP : 0<pool114 u v) (hs : X.S=Y.S)
    (hc : X.c=Y.c) (i : Fin 3) (he : sameUnique119 X Y i i) :
    X.c i*X.d i=Y.c i*Y.d i :=
  coeffUnique119 hP hs hc i he

example {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hh : centerUnique119 X Y W) (hs : X.S=Y.S)
    {Z T : ℕ → ℕ} (he : periodicData118 (u:=u) (v:=v) X.S X.c X.d Z X.E)
    (ht : periodicData118 (u:=u) (v:=v) Y.S Y.c Y.d T Y.E) :
    X.c=Y.c ∧ X.d=Y.d ∧
    (∀ L : ℕ, 0<L → ∀ i : Fin 3, ∀ q ∈ X.S i, X.E L i q=Y.E L i q) ∧
    (∀ M : ℕ, 0<M → ∀ i : Fin 3, valUnique119 X M i=valUnique119 Y M i) ∧
    (∀ M : ℕ, 0<M → Z M=T M) :=
  recoverUnique119 hu hv hc hne hP hd hw hh hs he ht

example {B L : ℕ} {S : primes118} {c d : values118}
    {E : ℕ → exps118} {e : signedExps118}
    (hs : disjoint118 S) (hB : 0<B) (hL : 0<L) (hd : B.totient∣L)
    (hc : ∀ i p, compatibleProfile118 (fun m => E m i p))
    (hr : followsDescent119 S E L e)
    (hb : ∀ i, ∀ p ∈ S i, (B:ℤ) ≤ e i p) (i : Fin 3) :
    term118 S (fun j => c j*d j) (posDescent119 e) i ≡ valueProfile118 S c d E B i [MOD B] :=
  seedDescent119 hs hB hL hd hc hr hb i

example {u v : ℕ} {S : primes118} {a : values118} {e : signedExps118}
    (he : ∀ i, ∀ p ∈ S i, 0 ≤ e i p)
    (hl : exactDescent119 u S a e) (hq : conicDescent119 u v S a e) (M : ℕ) :
    curveProfile118 u v M (term118 S a (posDescent119 e)) :=
  curveDescent119 he hl hq M

example {u v M : ℕ} {a : values118} (h : curveProfile118 u v (4*M) a) :
    primeCurve119 u v M a :=
  product119 h

example {S : primes118} {c d : values118} {E : ℕ → exps118} {r : ℕ}
    (hr : r.Prime) (hu : ∀ i, ∀ s ∈ S i, Nat.Coprime s r) (i : Fin 3) :
    valueProfile118 S c d E r i ≡ term118 S (fun j => c j*d j) (E (r-1)) i [MOD r] :=
  basic119 hr hu i

example {u v z : ℕ} {f : triple116 u v}
    {S : primes118} {c d : values118} {E : ℕ → exps118}
    (h : seedProfile118 f S c d E z)
    (he : ∀ p k : ℕ, p.Prime → curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)))
    (r : ℕ) (hr : r.Prime) (ho : ¬r∣pool114 u v) :
    primeCurve119 u v r (term118 S (fun j => c j*d j) (E (r-1))) :=
  exterior119 h he r hr ho

example {u m : ℕ} {S : primes118} {a : values118}
    {e : signedExps118} {w : exps118} {i : Fin 3}
    (hs : disjoint118 S) (he : exactDescent119 u S a e)
    (hu : ∀ j, j≠i → ∀ q ∈ S j, Nat.Coprime q m)
    (hr : ∀ j, j≠i → ∀ q ∈ S j, e j q ≡ (w j q:ℤ) [ZMOD (m.totient:ℤ)])
    (hw : eq118 u m (term118 S a w)) (hd : m∣term118 S a w i) :
    m∣2*term118 S a (posDescent119 e) i :=
  stepDescent119 hs he hu hr hw hd

example {m : ℕ} {S : primes118} {a : values118}
    {e : signedExps118} {w : exps118} {i : Fin 3}
    (hu : ∀ q ∈ S i, Nat.Coprime q m)
    (he : ∀ q ∈ S i, e i q ≡ (w i q:ℤ) [ZMOD (m.totient:ℤ)]) :
    term118 S a (posDescent119 e) i ≡
      term118 S a w i * denDescent119 S e i [MOD m] :=
  unitDescent119 hu he

example {p h : ℕ} {S : primes118} {a : values118}
    {i : Fin 3} {e : exps118}
    (hs : disjoint118 S) (ha : 0<a i) (hp : p∈S i)
    (hd : p^h ∣ 2*term118 S a e i) :
    h ≤ (2*a i).factorization p + e i p :=
  valDescent119 hs ha hp hd

example {u h p : ℕ} {S : primes118} {a : values118}
    {E : ℕ → exps118} {e : signedExps118} {i : Fin 3}
    (hs : disjoint118 S) (ha : 0<a i) (hp : p∈S i)
    (hl : allShifts118 u S a E) (he : exactDescent119 u S a e)
    (hr : ∀ j, j≠i → ∀ q ∈ S j,
      e j q ≡ (E (p^h).totient j q:ℤ) [ZMOD ((p^h).totient:ℤ)]) :
    h ≤ (2*a i).factorization p + (e i p).toNat :=
  forceDescent119 hs ha hp hl he hr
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
    print(f'PASS. {sum(n.endswith("119") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 119 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
