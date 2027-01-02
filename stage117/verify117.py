#!/usr/bin/env python3
"""Build a closed graph of Stage 90–117 source files and audit Stage 117.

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
roots = ['Main117']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('117')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111','112','113','114','115','116','117')):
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
    if n.endswith('117') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('117'):
            names += ['Stage117.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 5888
set_option maxHeartbeats 2300000

example {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {z u v s m n : ℕ} {α : ℕ → A} {β : ℕ → B}
    (hP : 0<pool114 u v) (hl : layer114 u v (pool114 u v) z)
    (ha : charRank117 (baseRank117 u v) s α) (hb : charRank117 (baseRank117 u v) m β)
    (i : Fin 3) (hn : supported114 (labelRank117 z u v i) n) :
    (axisRank117 i (α n),axisRank117 i (β n)) ∈
      Submodule.span K (Set.range (columnRank117 z u v α β)) :=
  columnHitRank117 (K:=K) hP hl ha hb i hn

example {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    {V : Submodule K (A × B)} {a : A} {b : B} (h : (a,b)∈V) :
    Nat.card {c : B // (a,c)∈V} =
      Nat.card K ^ (Module.finrank K V - Module.finrank K (V.map (LinearMap.fst K A B))) :=
  countRank117 h

example {ℓ : ℕ} [Fact ℓ.Prime] {V ι : Type*} [Fintype ι]
    [AddCommGroup V] [Module (ZMod ℓ) V] (c : ι → V) (x : V) (L : ι → ℕ) :
    x ∈ Submodule.span (ZMod ℓ) (Set.range c) ↔
      ∃ e : ι → ℕ, (∀ i, L i<e i) ∧ (∑ i, e i • c i)=x :=
  positiveRank117 (ℓ:=ℓ) c x L

example {ℓ : ℕ} [Fact ℓ.Prime] {A B ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module (ZMod ℓ) A] [AddCommGroup B] [Module (ZMod ℓ) B]
    (c : ι → A × B) {a : A} {b : B}
    (h : (a,b) ∈ Submodule.span (ZMod ℓ) (Set.range c)) (t : B) (L : ι → ℕ) :
    let V := Submodule.span (ZMod ℓ) (Set.range c)
    let W := movableRank117 V
    (∀ φ ∈ W.dualAnnihilator, φ t=φ b) ↔
      ∃ e : ι → ℕ, (∀ i, L i<e i) ∧ (∑ i, e i • c i)=(a,t) :=
  exactRank117 (ℓ:=ℓ) c h t L

example {s ℓ : ℕ} {J : Type*} [Fintype J] {p : J → ℕ}
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hd : ∀ i, ℓ∣p i-1) (hs : ∀ i, ¬p i∣s) :
    ∃ χ : ℕ → J → ZMod ℓ, charRank117 s (∏ i, p i) χ ∧
      (∀ i a b, a ≡ b [MOD p i] → χ a i=χ b i) ∧
      ∀ a : J → ZMod ℓ, ∃ n : ℕ, n.Coprime (∏ i, p i) ∧ χ n=a :=
  jointRank117 hp hi hd hs

example {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {z w u v s m M : ℕ} {α : ℕ → A} {β : ℕ → B}
    (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M) (hs : s∣pool114 u v) (hm : m∣M)
    (hz : w ≡ z [MOD v*pool114 u v]) (hl : layer114 u v M w)
    (ha : charRank117 (baseRank117 u v) s α) (hb : charRank117 (baseRank117 u v) m β) :
    (recordsRank117 z u v α,recordsRank117 w u v β) ∈
      Submodule.span K (Set.range (columnRank117 z u v α β)) :=
  layerRank117 (K:=K) hv hM hd hs hm hz hl ha hb

example {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    (V : Submodule K (A × B)) :
    Module.finrank K (V.map (LinearMap.fst K A B)) +
      Module.finrank K (movableRank117 V) = Module.finrank K V :=
  splitRank117 V

example {K A B ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    [Fintype ι] (c : ι → A × B) :
    let V := Submodule.span K (Set.range c)
    let I := V.map (LinearMap.fst K A B)
    let W := movableRank117 V
    Module.finrank K I + Module.finrank K B =
      Module.finrank K V + Module.finrank K W.dualAnnihilator ∧
    Module.finrank K I + Module.finrank K B ≤
      Fintype.card ι + Module.finrank K W.dualAnnihilator ∧
    ∀ a b b', (a,b) ∈ V → (a,b') ∈ V →
      ∀ φ ∈ W.dualAnnihilator, φ b = φ b' :=
  linearRank117 (K:=K) c

example {ℓ : ℕ} [Fact ℓ.Prime] {I J : Type*} [Fintype I] [Fintype J]
    {z u v s m : ℕ} {α : ℕ → I → ZMod ℓ} {β : ℕ → J → ZMod ℓ}
    (hv : 0<v) (hP : 0<pool114 u v) (hs : s∣pool114 u v)
    (hl : layer114 u v (pool114 u v) z)
    (ha : charRank117 (baseRank117 u v) s α) (hb : charRank117 (baseRank117 u v) m β) :
    let V := Submodule.span (ZMod ℓ) (Set.range (columnRank117 z u v α β))
    let R := V.map (LinearMap.fst (ZMod ℓ) _ _)
    let W := movableRank117 V
    (primesRank117 z u v).card ≤ (baseRank117 u v).primeFactors.card ∧
    Module.finrank (ZMod ℓ) R + 3*Fintype.card J =
      Module.finrank (ZMod ℓ) V + Module.finrank (ZMod ℓ) W.dualAnnihilator ∧
    Module.finrank (ZMod ℓ) R + 3*Fintype.card J ≤
      (primesRank117 z u v).card + Module.finrank (ZMod ℓ) W.dualAnnihilator ∧
    ∀ a : Fin 3 → J → ZMod ℓ, (recordsRank117 z u v α,a) ∈ V →
      ∀ M w : ℕ, 0<M → pool114 u v∣M → m∣M →
        w ≡ z [MOD v*pool114 u v] → layer114 u v M w →
        ∀ φ ∈ W.dualAnnihilator, φ (recordsRank117 w u v β) = φ a :=
  mainRank117 hv hP hs hl ha hb

example {s p ℓ : ℕ} (hp : p.Prime) (hd : ℓ∣p-1) (hs : ¬p∣s) :
    ∃ χ : ℕ → ZMod ℓ, charRank117 s p χ ∧
      ∀ a : ZMod ℓ, ∃ n : ℕ, n.Coprime p ∧ χ n=a :=
  primeRank117 hp hd hs

example {J : Type*} {p : J → ℕ} (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (a : J → ℕ) (s : Finset J) :
    ∃ n : ℕ, ∀ i ∈ s, n ≡ a i [MOD p i] :=
  crtRank117 hp hi a s

example {z u v : ℕ} (hP : 0<pool114 u v)
    (hl : layer114 u v (pool114 u v) z) :
    primesRank117 z u v ⊆ (baseRank117 u v).primeFactors ∧
    ∀ p : ℕ, p.Prime → ∀ i : Fin 3, p∣labelRank117 z u v i →
      p ∈ primesRank117 z u v ∧
        ∀ j : Fin 3, p∣labelRank117 z u v j ↔ j=i :=
  supportRank117 hP hl

example {z w u v M : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hz : w ≡ z [MOD v*pool114 u v]) (hl : layer114 u v M w) (i : Fin 3) :
    ∃ n : ℕ, supported114 (labelRank117 z u v i) n ∧
      n ≡ target114 w u v i.val [MOD M] ∧
      ∀ p : ℕ, p.Prime → (p∣n ↔ p∣labelRank117 z u v i) :=
  stableRank117 hv hM hd hz hl i

example {z x u v M p : ℕ} (hv : 0<v) (hM : 0<M)
    (hd : pool114 u v∣M) (hp : p.Prime) (hpM : ¬p∣M) (hl : layer114 u v M z)
    (hx : ∀ i : ℕ, i≤2 → ∃ n : ℕ, supported114 (base114 u v i) n ∧
      n ≡ target114 z u v i [MOD M] ∧ value116 z u v i n ≡ poly112 x u v i [MOD p]) :
    ∃ w : ℕ, w ≡ z [MOD v*M] ∧ w ≡ x [MOD p] ∧ layer114 u v (M*p) w :=
  attachRank117 hv hM hd hp hpM hl hx

example {u v M p : ℕ} {f : triple116 u v}
    (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M) (hp : p.Prime) (hpM : ¬p∣M)
    (hf : anchors116 u v f) (hr : rooted116 u v f M)
    (hfit : ∀ a : Fin 3 → ℕ, (∀ i, ¬p∣a i) → ∃ x : ℕ, ∀ i : Fin 3, ∃ e : ℕ,
      a i * ((f i).val^(outside116 M (f i).val).totient)^e ≡ poly112 x u v i.val [MOD p]) :
    rooted116 u v f (M*p) :=
  surviveRank117 hv hM hd hp hpM hf hr hfit

example {p a b h : ℕ} (hp : p.Prime) (hd : p^(2*h)∣a*b) :
    p^h∣a ∨ p^h∣b :=
  powerAnchor117 hp hd

example {u v z w i p h : ℕ} (hi : i≤2)
    (hp : p.Prime) (hc : p.Coprime u)
    (ha : p^(2*h)∣poly112 z u v i) (hb : p^(2*h)∣poly112 w u v i) :
    z ≡ w [MOD p^h] ∨ p^h∣z+w+(3-i) :=
  compareAnchor117 hi hp hc ha hb

example {u v z M i p : ℕ} (hv : 0<v) (hl : layer114 u v M z)
    (hi : i≤2) (hp : p.Prime) (hd : p∣M) (ht : p∣target114 z u v i) : p∣z+i :=
  supportAnchor117 hv hl hi hp hd ht

example {u v z i d : ℕ} (h : d∣target114 z u v i) :
    d∣poly112 z u v i :=
  polyAnchor117 h

example {u v z i p : ℕ} (hc : u.Coprime v) (hp : p.Prime)
    (h : p∣target114 z u v i) : p.Coprime u :=
  unitAnchor117 hc hp h

example {i : ℕ} (hi : i≤2) (u v z d : ℕ) :
    poly112 (z+d) u v i = poly112 z u v i+slopeAnchor117 u z i*d+u*d^2 :=
  taylorAnchor117 hi u v z d

example {p v b : ℕ} (hv : 0<v) (hp : p.Prime) (hb : v<2^b) :
    v.factorization p < b :=
  smallAnchor117 hv hp hb

example {u v z i p b : ℕ} (hu : 0<u) (hne : u≠v)
    (hu4 : u≠4*v) (hi : i≤2) (hp : p.Prime) (hb : v+4*u*(u+v)<2^b)
    (ht : p^b∣poly112 z u v i) : ¬p^b∣slopeAnchor117 u z i :=
  derivAnchor117 hu hne hu4 hi hp hb ht

example {p c : ℕ} (hp : p.Prime) (hc : ¬p∣c) (y : ℕ) :
    ∃ s : ℕ, p∣y+c*s :=
  digitAnchor117 hp hc y

example {v p L b m a : ℕ}
    (hv : v.factorization p < b) (ha : a<b) (hm : 3*b≤m) (s : ℕ) :
    v*(L*p^b)∣p^(m-a)*((v/p^(v.factorization p)*L)*s) :=
  scaleAnchor117 (L:=L) hv ha hm s

example {u v z i p b L m : ℕ} (hu : 0<u) (hv : 0<v)
    (hne : u≠v) (hu4 : u≠4*v) (hi : i≤2) (hp : p.Prime)
    (hb : v+4*u*(u+v)<2^b) (hL : ¬p∣L) (hm : 3*b≤m)
    (ht : p^m∣poly112 z u v i) :
    ∃ w : ℕ, z ≡ w [MOD v*(L*p^b)] ∧ p^(m+1)∣poly112 w u v i :=
  stepAnchor117 hu hv hne hu4 hi hp hb hL hm ht

example {u v z i p b L : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (hu4 : u≠4*v) (hi : i≤2) (hp : p.Prime) (hb : v+4*u*(u+v)<2^b)
    (hL : ¬p∣L) (ht : p^(3*b)∣target114 z u v i) (k : ℕ) :
    ∃ w : ℕ, z ≡ w [MOD v*(L*p^b)] ∧ p^k∣target114 w u v i :=
  henselAnchor117 hu hv hne hu4 hi hp hb hL ht k

example {u v z w M N i p h : ℕ} (hv : 0<v) (hc : u.Coprime v)
    (hz : layer114 u v M z) (hw : layer114 u v N w)
    (hi : i≤2) (hp : p.Prime) (hm : p∣M) (hn : p∣N) (hh : 0<h)
    (ha : p^(2*h)∣target114 z u v i) (hb : p^(2*h)∣target114 w u v i) :
    z ≡ w [MOD p^h] ∨ (i=1 ∨ p=3) ∧ p^h∣z+w+(3-i) :=
  rowAnchor117 hv hc hz hw hi hp hm hn hh ha hb

example {u v z p b L d : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (hu4 : u≠4*v) (hp : p.Prime) (hb : v+4*u*(u+v)<2^b) (hb0 : 0<b)
    (hL : ¬p∣L) (hd : 4*b≤d) (hl : layer114 u v (L*p^d) z) :
    ∃ w : ℕ, z ≡ w [MOD v*(L*p^b)] ∧ ∀ i : ℕ, i≤2 →
      (p^(3*b)∣target114 z u v i → p^(d+1)∣target114 w u v i) ∧
      (p∣target114 z u v i → ¬p^(3*b)∣target114 z u v i → z=w) :=
  shiftAnchor117 hu hv hne hu4 hp hb hb0 hL hd hl

example {u v M N h z w : ℕ} {f : triple116 u v}
    (hv : 0<v) (hc : u.Coprime v) (hf : anchors116 u v f) (hh : 0<h)
    (hm : (pool114 u v)^(2*h)∣M) (hn : (pool114 u v)^(2*h)∣N)
    (hz : witnessAnchor117 f M z) (hw : witnessAnchor117 f N w) :
    ∃ b : Bool × Bool, profileAnchor117 f h z w b.1 b.2 :=
  choiceAnchor117 hv hc hf hh hm hn hz hw

example {u v h z : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f) (hh : 0<h)
    (hz : witnessAnchor117 f ((pool114 u v)^(2*h)) z)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) :
    ∃ b : Bool × Bool, ∀ M : ℕ, 0<M → pool114 u v∣M →
      ∃ w : ℕ, witnessAnchor117 f M w ∧ profileAnchor117 f h z w b.1 b.2 :=
  fourAnchor117 hu hv hc hne hf hh hz H

example {v r m : ℕ} (h2V : v.Coprime 2) (h2R : Nat.Coprime 2 r)
    (h5R : Nat.Coprime 5 r) (hVR : v.Coprime r) (hr : r.Prime)
    (hcV : v.Coprime m) (hcR : r.Coprime m) (hc5 : Nat.Coprime 5 m)
    (hc2 : Nat.Coprime 2 m) (t : ℕ) :
    ∃ z : ℕ, v∣z ∧ 5∣z ∧ 2∣z+1 ∧ r∣z+2 ∧ z ≡ t [MOD m] :=
  crtFamily117 h2V h2R h5R hVR hr hcV hcR hc5 hc2 t

example {a b d v r u : ℕ}
    (ed : d=1+stepFamily117*(2+3*b))
    (ev : v=d+5*stepFamily117*(2+3*a))
    (er : r=6710887*d+3*stepFamily117*(2+3*a))
    (eu : u=v+2^24*d) (hd : d.Prime) (hv : v.Prime) (hr : r.Prime) :
    u.Coprime v ∧ 3*97∣u ∧ d ≡ u [MOD 8] ∧ 2*u+v=5*r ∧ (pool114 u v).Coprime 6533 ∧
    (∀ p : ℕ, p=47 ∨ p=139 → ∃ z : ℕ, v∣z ∧ 5∣z ∧ 2∣z+1 ∧ r∣z+2 ∧
      ∀ n B : ℕ, ∃ i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
        5^i ≡ target114 z u v 0 [MOD (97*p)^n] ∧
        2^j ≡ target114 z u v 1 [MOD (97*p)^n] ∧
        r^k ≡ target114 z u v 2 [MOD (97*p)^n]) ∧
    (∀ x : ℕ, ¬shadowFamily117 u v modulusFamily117 x) ∧
    (∀ M x : ℕ, 0<M → pool114 u v∣M → 6533∣M → ¬layer114 u v M x) ∧
    ¬match113 u v :=
  mainFamily117 ed ev er eu hd hv hr

example {a e t m : ℕ} (hm : 0<m) (ha : fullMix114 (a^2208) m)
    (ht : a^e ≡ t [MOD m]) (n B : ℕ) :
    ∃ i : ℕ, B ≤ i ∧ a^i ≡ t [MOD m^n] :=
  powerFamily117 hm ha ht n B

example {p a : ℕ} (hp : p=47 ∨ p=139)
    (ha : a=2 ∨ a=5 ∨ a=6710887) :
    fullMix114 (a^2208) (97*p) :=
  baseFamily117 hp ha

example {p r : ℕ} (hp : p=47 ∨ p=139) (hr : 0<r)
    (he : r ≡ 6710887 [MOD modulusFamily117^2]) : fullMix114 (r^2208) (97*p) :=
  actualFamily117 hp hr he

example {u v r p : ℕ}
    (hu : u ≡ 16777217 [MOD modulusFamily117]) (hv : v ≡ 1 [MOD modulusFamily117])
    (hv' : v.Prime) (hr : 0<r) (he : r ≡ 6710887 [MOD modulusFamily117^2])
    (hp : p=47 ∨ p=139) :
    ∃ a : ℕ, ∀ z : ℕ, z ≡ a [MOD 97*p] → ∀ n B : ℕ, ∃ i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
      5^i ≡ target114 z u v 0 [MOD (97*p)^n] ∧
      2^j ≡ target114 z u v 1 [MOD (97*p)^n] ∧
      r^k ≡ target114 z u v 2 [MOD (97*p)^n] :=
  projectedFamily117 hu hv hv' hr he hp

example {b n : ℕ} (hn : 0<n)
    (hp : ∀ p : ℕ, p.Prime → p∣n → inFamily117 b p) : inFamily117 b n :=
  supportFamily117 hn hp

example {u v : ℕ} (hu : u ≡ 16777217 [MOD modulusFamily117])
    (hv : v ≡ 1 [MOD modulusFamily117]) (x i : ℕ) :
    poly112 x u v i ≡ poly112 x 16777217 1 i [MOD modulusFamily117] :=
  polyFamily117 hu hv x i

example {n b x i : ℕ} (hb : b=2 ∨ b=5 ∨ b=6710887)
    (hn : 0<n) (hs : ∀ p : ℕ, p.Prime → p∣n → inFamily117 b p)
    (he : n ≡ poly112 x 16777217 1 i [MOD modulusFamily117]) :
    ∃ k : ℕ, (b^6)^k ≡ poly112 x 16777217 1 i [MOD 6533] :=
  reduceFamily117 hb hn hs he

example {u v r : ℕ}
    (hu : u ≡ 16777217 [MOD modulusFamily117]) (hv : v ≡ 1 [MOD modulusFamily117])
    (hr : r ≡ 6710887 [MOD modulusFamily117]) (hrp : r.Prime) (he : 2*u+v=5*r)
    (hV : ∀ p : ℕ, p.Prime → p∣v → p ≡ 1 [MOD modulusFamily117])
    (hD : ∀ p : ℕ, p.Prime → p∣u-v+(v-u) → p=2 ∨ p ≡ 1 [MOD modulusFamily117]) :
    coverFamily117 u v :=
  sufficientFamily117 hu hv hr hrp he hV hD

example {a b d v r u : ℕ}
    (ed : d=1+stepFamily117*(2+3*b))
    (ev : v=d+5*stepFamily117*(2+3*a))
    (er : r=6710887*d+3*stepFamily117*(2+3*a))
    (eu : u=v+2^24*d) (hd : d.Prime) (hv : v.Prime) (hr : r.Prime) :
    u.Coprime v ∧ 3*97∣u ∧ d ≡ u [MOD 8] ∧ 2*u+v=5*r ∧
    (pool114 u v).Coprime 6533 ∧ r ≡ 6710887 [MOD modulusFamily117^2] ∧
    coverFamily117 u v ∧ ¬match113 u v :=
  progressionFamily117 ed ev er eu hd hv hr

example {u v x : ℕ} (hu : u ≡ 16777217 [MOD modulusFamily117])
    (hv : v ≡ 1 [MOD modulusFamily117]) : ¬shadowFamily117 u v modulusFamily117 x :=
  rejectFamily117 (x:=x) hu hv

example {u v M x : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hm : 6533∣M) (hc : coverFamily117 u v) : ¬layer114 u v M x :=
  layerFamily117 (x:=x) hv hM hd hm hc

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (h : coverFamily117 u v) : ¬match113 u v :=
  excludeFamily117 hu hv hc h

example : ¬match113 916286011397627877609 7315125856016617 :=
  exampleFamily117

example {u v A p b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hb : valid117 u v (A*p) b) (hf : anchors116 u v f) (hr : regular117 f A p)
    (h : persists117 f A) (hfit : fit117 f (A^(4*b)) p) :
    persists117 f (A*p) :=
  adjoin117 hu hv hc hne hA hd hp hpA hb hf hr h hfit

example {u v A L p b d : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hne : u≠v) (hu4 : u≠4*v) (hA : 0<A)
    (hp : p.Prime) (hpa : p∣A) (hpL : ¬p∣L) (hL : supported114 A L)
    (hd : 4*b≤d) (hvld : valid117 u v A b) (hdm : pool114 u v∣L*p^d)
    (hf : anchors116 u v f) (hr : rooted116 u v f (L*p^d)) :
    rooted116 u v f (L*p^(d+1)) :=
  advance117 hu hv hne hu4 hA hp hpa hpL hL hd hvld hdm hf hr

example {A L B q p b n t : ℕ} (hA : 0<A) (hL : supported114 A L)
    (hpL : ¬p∣L) (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hqb : q∣B) (hb : rate117 A p q ≤ b)
    (hs : supported114 B n) (hf : ∀ a : ℕ, q^a∣L → q^a∣n)
    (ht : n ≡ t [MOD p^(n.factorization p+b)]) (k : ℕ) :
    ∃ r : ℕ, supported114 B r ∧ r ≡ n [MOD L] ∧ r ≡ t [MOD p^k] :=
  correct117 hA hL hpL hp hq hne hqb hb hs hf ht k

example {B L n t p : ℕ} (hp : p.Prime) (hpL : ¬p∣L) (hL : 0<L)
    (hs : supported114 B n) (hpb : p∣B) (k : ℕ) (ht : p^k∣t) :
    ∃ r : ℕ, supported114 B r ∧ r ≡ n [MOD L] ∧ r ≡ t [MOD p^k] :=
  vanish117 hp hpL hL hs hpb k ht

example {u v M W : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hm : 0<M) (hd : pool114 u v∣M)
    (hw : 0<W) (hco : (pool114 u v).Coprime W)
    (hf : ∀ f : triple116 u v, anchors116 u v f → ¬rooted116 u v f (M*W))
    (h : match113 u v) : boundedMatch117 u v M :=
  bounded117 hu hv hc hm hd hw hco hf h

example {u v W b : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) (hb : valid117 u v (pool114 u v*W) b) :
    complete117 u v (pool114 u v*W) ↔
      boundedMatch117 u v ((pool114 u v)^(4*b)) ∨
      ∃ f : triple116 u v, anchors116 u v f ∧ rooted116 u v f ((pool114 u v*W)^(4*b)) :=
  decision117 hu hv hc hne hw hco hb

example {u v A : ℕ} (hA : 0<A) (hd : pool114 u v∣A) :
    valid117 u v A (depth117 u v A) :=
  depthSpec117 hA hd

example {A p q : ℕ} (hA : 0<A) (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) :
    let a := q^(stride117 A p)
    let e := rate117 A p q
    0<a ∧ 0<e ∧ (p=2 → 2≤e) ∧ (¬p∣a) ∧ p^e∣a-1 ∧ ¬p^(e+1)∣a-1 :=
  rateSpec117 hA hp hq hne

example {u v A b : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hb : valid117 u v A b) :
    (∃ z : ℕ, layer114 u v (A^(bound117 u v A b)) z) ↔ complete117 u v A :=
  finite117 hu hv hc hne hA hd hb

example {u v A b N : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hb : valid117 u v A b)
    (hf : anchors116 u v f) (hr : rooted116 u v f (A^(4*b)))
    (hs : supported114 A N) : rooted116 u v f (A^(4*b)*N) :=
  grow117 hu hv hc hne hA hd hb hf hr hs

example {u v A b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hb : valid117 u v A b)
    (hf : anchors116 u v f) :
    rooted116 u v f (A^(4*b)) ↔
      ∀ N : ℕ, supported114 A N → pool114 u v∣N → rooted116 u v f N :=
  finiteRoot117 hu hv hc hne hA hd hb hf

example {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f)
    (hbad : ∃ W : ℕ, 0<W ∧ ¬persists117 f (pool114 u v*W)) :
    ∃ W : ℕ, 0<W ∧ ¬persists117 f (pool114 u v*W) ∧
      ∀ p : ℕ, p.Prime → p∣W →
        let A := pool114 u v*(W/p)
        (¬p∣A) ∧ persists117 f A ∧
          (regular117 f A p → ¬fit117 f (A^(4*depth117 u v (A*p))) p) :=
  minimal117 hu hv hc hne hf hbad

example {A L p : ℕ} (hA : 0<A) (hL : supported114 A L)
    (hpL : ¬p∣L) : L ∣ (outside116 A p)^L :=
  supportedOff117 hA hL hpL

example {A L p q n : ℕ} (hA : 0<A) (hL : supported114 A L)
    (hpL : ¬p∣L) (hq : q.Prime)
    (hf : ∀ a : ℕ, q^a∣L → q^a∣n) (j : ℕ) :
    n*(q^(stride117 A p))^((outside116 A p)^L*j) ≡ n [MOD L] :=
  neutral117 hA hL hpL hq hf j

example {B n q : ℕ} (hs : supported114 B n) (hqp : 0<q) (hq : q∣B) (j : ℕ) :
    supported114 B (n*q^j) :=
  extend117 hs hqp hq j

example {M q t : ℕ} (hm : 0<M) (hq : q.Prime)
    (ht : ∀ a : ℕ, q^a∣M → q^a∣t) : q.Coprime (M/(t.gcd M)) :=
  cancelFull117 hm hq ht

example {u v A p h : ℕ} {f : triple116 u v}
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hh : 0<h) (hf : anchors116 u v f) (hr : regular117 f A p)
    (hw : rooted116 u v f (A^h*p)) (k : ℕ) : rooted116 u v f (A^h*p^k) :=
  regularLift117 hA hd hp hpA hh hf hr hw k

example {A L B q p b d n t w : ℕ} (hA : 0<A) (hL : supported114 A L)
    (hpL : ¬p∣L) (hp : p.Prime) (hq : q.Prime)
    (hqb : q∣B) (hb : 0<b) (hd : 4*b≤d)
    (hr : p≠q → rate117 A p q ≤ b)
    (hs : supported114 B n) (hf : ∀ a : ℕ, q^a∣L*p^d → q^a∣t)
    (ht : n ≡ t [MOD L*p^d]) (hw : t ≡ w [MOD L*p^b])
    (hh : p^(3*b)∣t → p^(d+1)∣w) (he : p∣t → ¬p^(3*b)∣t → t=w) :
    (∃ r : ℕ, supported114 B r ∧ r ≡ w [MOD L*p^(d+1)]) ∧
      ∀ a : ℕ, q^a∣L*p^(d+1) → q^a∣w :=
  row117 hA hL hpL hp hq hqb hb hd hr hs hf ht hw hh he

example {u v : ℕ} {f : triple116 u v}
    (hc : u.Coprime v) (hf : anchors116 u v f) : u≠4*v :=
  four117 hc hf

example {u v A M p b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpa : p∣A)
    (hvld : valid117 u v A b) (hM : supported114 A M) (hm : A^(4*b)∣M)
    (hf : anchors116 u v f) (hr : rooted116 u v f M) :
    rooted116 u v f (M*p) :=
  step117 hu hv hc hne hA hd hp hpa hvld hM hm hf hr

example {u v A : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) :
    complete117 u v A ↔
      ∃ z : ℕ, z<v*modulus117 u v A ∧ layer114 u v (modulus117 u v A) z :=
  main117 hu hv hc hne hA hd

example {u v : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∀ N : ℕ, 0<N → pool114 u v∣N → ∃ z : ℕ, layer114 u v N z) ↔
    ∀ W : ℕ, 0<W → (pool114 u v).Coprime W →
      let M := modulus117 u v (pool114 u v*W)
      ∃ z : ℕ, z<v*M ∧ layer114 u v M z :=
  global117 hu hv hc hne

example : ¬match113 161338459158897076289943674088965927683607787942321440767665 161338459127560673855637127640319328369863982514457453870769 :=
  exampleLock117

example (k : ℕ) :
    (33554435^3)^(k%23) ≡ (33554435^3)^k [MOD 6533] :=
  cycleLock117 k

example (k : ℕ) : 2^(k%138) ≡ 2^k [MOD 6533] :=
  cycleCenter117 k

example (i : Fin 23) (j : Fin 138)
    (h : relationPair116 16777217 1 6533 ((33554435^3)^i.val) (2^j.val)) :
    i.val=0 ∧ j.val=0 :=
  tableLock117 i j h

example {s g n : ℕ} (hn : 0<n)
    (hp : ∀ p : ℕ, p.Prime → p∣n → pairLock117 s g p) : pairLock117 s g n :=
  supportLock117 hn hp

example {n : ℕ} (hn : 0<n)
    (hp : ∀ p : ℕ, p.Prime → p∣n → ∃ k : ℕ, p ≡ 2^k [MOD 6533]) :
    ∃ k : ℕ, n ≡ 2^k [MOD 6533] :=
  centerLock117 hn hp

example {x : ℕ}
    (hc : ∃ j : ℕ, 2^j ≡ poly112 x 16777217 1 1 [MOD 6533])
    (he : ∀ i : ℕ, i=0 ∨ i=2 → ∃ k : ℕ, (33554435^3)^k ≡ poly112 x 16777217 1 i [MOD 6533]) :
    False :=
  rejectLock117 hc he

example {u v M x : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hm : 6533∣M) (hc : coverLock117 u v) : ¬layer114 u v M x :=
  layerLock117 (x:=x) hv hM hd hm hc

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (h : coverLock117 u v) : ¬match113 u v :=
  excludeLock117 hu hv hc h

example {p a b S : ℕ} (hp : p=47 ∨ p=139)
    (hb : b=279896574222 ∨ b=16777216 ∨ b=110881854592)
    (ha : 0<a) (he : a ≡ b [MOD modulusFamily117^2])
    (hc : (97*p).Coprime S) (hs : fullMix114 (a^2208) S) :
    fullMix114 (a^2208) (97*p*S) :=
  mixLock117 hp hb ha he hc hs

example {u v S p C D R : ℕ}
    (hu : u ≡ 16777217 [MOD modulusFamily117]) (hv : v ≡ 1 [MOD modulusFamily117])
    (hs : 0<S) (hsu : S∣u) (hsv : v ≡ 1 [MOD S])
    (hp : p=47 ∨ p=139) (hc : (97*p).Coprime S)
    (hd : ∀ t : ℕ, t∣v → t ≡ 1 [MOD 97*p*S])
    (hC : baseLock117 S C 279896574222 3)
    (hD : baseLock117 S D 16777216 2)
    (hR : baseLock117 S R 110881854592 3) :
    ∃ a : ℕ, ∀ z : ℕ, z ≡ a [MOD 97*p] → ∀ n B : ℕ, ∃ i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
      C^i ≡ target114 z u v 0 [MOD (97*p*S)^n] ∧
      D^j ≡ target114 z u v 1 [MOD (97*p*S)^n] ∧
      R^k ≡ target114 z u v 2 [MOD (97*p*S)^n] :=
  projectLock117 hu hv hs hsu hsv hp hc hd hC hD hR

example {u v W b : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) (hb : valid117 u v (pool114 u v*W) b) :
    let P := pool114 u v
    complete117 u v (P*W) ↔
      ∃ z : ℕ, layer114 u v (P^bound117 u v P b * W^(4*b)) z :=
  mixed117 hu hv hc hne hw hco hb

example {u v A p b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hb : valid117 u v (A*p) b) (hf : anchors116 u v f) (hr : regular117 f A p) :
    persists117 f (A*p) ↔ rooted116 u v f (A^(4*b)*p) :=
  regularTest117 hu hv hc hne hA hd hp hpA hb hf hr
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
    print(f'PASS. {sum(n.endswith("117") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 117 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
