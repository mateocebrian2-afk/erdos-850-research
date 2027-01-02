#!/usr/bin/env python3
"""Build a closed graph of Stage 90–116 source files and audit Stage 116.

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
roots = ['Main116']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('116')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111','112','113','114','115','116')):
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
    if n.endswith('116') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('116'):
            names += ['Stage116.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 5888
set_option maxHeartbeats 2300000

example {S : Type*} [CommRing S] (u v w a b c : S)
    (hu : IsUnit (2*u)) (he : a+c=2*b+2*u)
    (hf : a^2+c^2+4*u*v=2*a*c+4*u*(b+u))
    (hd : 2*u*(w+1)+c=a) :
    a=u*((w+1)*(w+2))+v ∧ b=u*(w*(w+2))+v ∧ c=u*(w*(w+1))+v :=
  reconstruct116 u v w a b c hu he hf hd

example {u v A p d z : ℕ} {C : ℕ → ℕ} (_hA : 0<A) (hd : pool114 u v∣A)
    (hp : p.Prime) (hpA : ¬p∣A) (ho : Odd p) (hk : 0<d)
    (hz : ∀ i : ℕ, i≤2 → C i ≡ poly112 z u v i [MOD p])
    (he : C 0+C 2=2*C 1+2*u)
    (hf : C 0^2+C 2^2+4*u*v=2*C 0*C 2+4*u*(C 1+u)) :
    ∃ w : ℕ, z ≡ w [MOD v*(A*p)] ∧ ∀ i : ℕ, i≤2 → C i ≡ poly112 w u v i [MOD p^d] :=
  adjust116 _hA hd hp hpA ho hk hz he hf

example {u v M z : ℕ} (hm : 0<M) (hd : pool114 u v∣M)
    (hl : layer114 u v M z) (hf : full116 u v M z) :
    ∃ f : triple116 u v, anchors116 u v f ∧ rooted116 u v f M :=
  anchorsAt116 hm hd hl hf

example {u v M N : ℕ} {f : triple116 u v}
    (hm : 0<M) (hd : pool114 u v∣M) (hn : 0<N) (hmn : M∣N)
    (h : rooted116 u v f N) : rooted116 u v f M :=
  rootedDown116 hm hd hn hmn h

example {u v A k z i L : ℕ} {n : ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hk : 0<k)
    (hn : ∀ j : ℕ, j≤2 → supported114 (base114 u v j) (n j) ∧
      n j ≡ target114 z u v j [MOD A^k])
    (hi : i≤2) (hl : n i≤L) (hb : rowBound116 u v (v*L)<2^k)
    (j : ℕ) (hj : j≤2) : n j ≤ rowBound116 u v (v*L) :=
  boundRows116 hu hv hc hne ha hd hk hn hi hl hb j hj

example {u v A k M N z : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hm : 0<M) (hn : 0<N)
    (hk : precision116 u v M+2≤k) (hak : A^k∣N) (hmn : M∣N)
    (hl : layer114 u v N z) :
    (∃ x : ℕ, x≤span116 u v M ∧ candidate114 u v x (precision116 u v M)) ∨
      full116 u v M z :=
  branch116 hu hv hc hne ha hd hm hn hk hak hmn hl

example {u v A : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hne : u≠v) (ha : 0<A) (hd : pool114 u v∣A) :
    match113 u v ↔ ∃ L : ℕ, ∀ k : ℕ, 0<k →
      ∃ z i n : ℕ, i≤2 ∧ layer114 u v (A^k) z ∧ n≤L ∧
        supported114 (base114 u v i) n ∧ n ≡ target114 z u v i [MOD A^k] :=
  bounded116 hu hv hc hne ha hd

example {A : ℕ} (hA : 0<A) (h : ℕ) :
    (A^h).totient ∣ A.totient*A^h :=
  totientBoundLift116 hA h

example {A M h t p q : ℕ} (hA : 0<A) (hM : 0<M)
    (hdiv : M∣A^h) (hp : p.Prime)
    (hpA : ¬p∣A) (hq : q.Prime) (hqA : q∣A) :
    powerLiftIndex116 M t p q ≤ (q^((p-1)*A.totient)-1).factorization p :=
  indexBoundLift116 (t:=t) hA hM hdiv hp hpA hq hqA

example {u v M z a b : ℕ} (hu : 0<u)
    (ha : a ≡ poly112 z u v 0 [MOD 2*u*M])
    (hb : b ≡ poly112 z u v 2 [MOD 2*u*M]) :
    ∃ X : ℕ, X≤a+b ∧ (z+1 ≡ X [MOD M] ∨ z+1+X ≡ 0 [MOD M]) :=
  center116 hu ha hb

example {B M t p q : ℕ} (hM : 0<M) (hB : B∣M)
    (hp : p.Prime) (hpM : ¬p∣M) (hq : saturatedLift116 B M t q) :
    let b := powerLiftIndex116 M t p q
    (0<b ∧ moveLift116 B M t p b) ∧
    (¬p∣(M/(t.gcd M)).totient → ¬ q^(p-1) ≡ 1 [MOD p^2] → b=1) :=
  criticalLift116 hM hB hp hpM hq

example (u v : ℕ) : 2∣pool114 u v :=
  evenPool116 u v

example {u v M z w : ℕ} (hM : 0<M) (hd : pool114 u v∣M)
    (hv : 0<v) (hz : z ≡ w [MOD v*M]) (hl : layer114 u v M z) :
    layer114 u v M w :=
  direct116 hM hd hv hz hl

example {u v M z : ℕ} (hv : 0<v) (hl : layer114 u v M z) :
    (¬z+1 ≡ 0 [MOD v*M]) ∧ 0<z :=
  boundary116 hv hl

example {u v z i j m c : ℕ} (hi : i≤2) (hj : j≤2) (hij : i≠j)
    (h : c ≡ poly112 z u v i [MOD m]) (hd : m∣poly112 z u v j) :
    c^2+u*(if i=1 then c else 0)+u*v*(if i≠1 ∧ j≠1 then 4 else 1)
      ≡ (if i=1 then 0 else 2*u*c) [MOD m] :=
  eliminate116 hi hj hij h hd

example {u v z i j m c L : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (hc : u.Coprime c) (hl : c≤L) (hi : i≤2) (hj : j≤2) (hij : i≠j)
    (h : c ≡ poly112 z u v i [MOD m]) (hd : m∣poly112 z u v j) :
    m ≤ rowBound116 u v L :=
  limit116 hu hv hne hc hl hi hj hij h hd

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hno : ¬match113 u v)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → ∃ z : ℕ, layer114 u v M z) :
    ∃ f : triple116 u v, anchors116 u v f ∧
      ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M :=
  fixed116 hu hv hc hne hno H

example {N : ℕ} (P : ℕ) (hn : 0<N) :
    ∃ h W : ℕ, 0<h ∧ 0<W ∧ P.Coprime W ∧ N∣P^h*W :=
  split116 P hn

example {u v : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∀ N : ℕ, 0<N → pool114 u v∣N → ∃ z : ℕ, layer114 u v N z) ↔
      ∀ W : ℕ, 0<W → (pool114 u v).Coprime W → passes116 u v (packet116 u v W) :=
  global116 hu hv hc hne

example {u v W t : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W)
    (hl : passes116 u v (packet116 u v W)) (ht : supported114 W t) :
    passes116 u v (packet116 u v W*t) :=
  multiply116 hu hv hc hne hw hco hl ht

example {u v W : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) :
    passes116 u v (packet116 u v W) ↔
      ∀ t : ℕ, supported114 W t → passes116 u v t :=
  joint116 hu hv hc hne hw hco

example {u v M x : ℕ} (hv : 0<v) (h3 : ¬3∣2*u)
    (h : coverFamily116 u v) (hM : 0<M) (hd : pool114 u v∣M) (hm : 3∣M) :
    ¬ layer114 u v M x :=
  layerFamily116 (x:=x) hv h3 h hM hd hm

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (h3 : ¬3∣2*u) (h : coverFamily116 u v) :
    ¬ match113 u v :=
  jointFamily116 hu hv hc h3 h

example {u v r : ℕ} (hu : 1885∣u)
    (hd : ∀ p : ℕ, p.Prime → p∣u-v+(v-u) → agreeFamily116 5 p)
    (hv : ∀ p : ℕ, p.Prime → p∣v →
      agreeFamily116 5 p ∧ agreeFamily116 13 p ∧ agreeFamily116 29 p)
    (he : ∀ p : ℕ, p.Prime → p∣2*u+v → p=11 ∨ p=17 ∨ p=r)
    (hr : agreeFamily116 5 r ∧ agreeFamily116 13 r) : coverFamily116 u v :=
  threeFamily116 hu hd hv he hr

example {u v M p x b : ℕ} (hM : 0<M) (hd : pool114 u v∣M)
    (hp : p.Prime) (hpM : ¬p∣M) (ho : Odd p) (hb : 0<b)
    (hh : ∀ i : ℕ, i≤2 → ∃ d : ℕ, 0<d ∧ d≤b ∧
        moveLift116 (base114 u v i) M (target114 x u v i) p d)
    (hl : layer114 u v (M*p^b) x) (k : ℕ) :
    layer114 u v (M*p^k) x :=
  layerLift116 hM hd hp hpM ho hb hh hl k

example {u v M p x : ℕ} (hM : 0<M) (hd : pool114 u v∣M)
    (hp : p.Prime) (hpM : ¬p∣M) (ho : Odd p)
    (hh : ∀ i : ℕ, i≤2 → ∃ q : ℕ,
        saturatedLift116 (base114 u v i) M (target114 x u v i) q ∧
        ¬p∣(M/((target114 x u v i).gcd M)).totient ∧
        ¬ q^(p-1) ≡ 1 [MOD p^2])
    (hl : layer114 u v (M*p) x) (k : ℕ) :
    layer114 u v (M*p^k) x :=
  singleLift116 hM hd hp hpM ho hh hl k

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∀ W : ℕ, 0<W → (pool114 u v).Coprime W → passes116 u v (packet116 u v W)) ↔
      match113 u v ∨ ∃ f : triple116 u v, anchors116 u v f ∧
        ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M :=
  main116 hu hv hc hne

example {u v M : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hm : 0<M) (hd : pool114 u v∣M)
    (he : ∀ f : triple116 u v, anchors116 u v f → ¬rooted116 u v f M) :
    match113 u v ↔ ∃ x : ℕ, x≤span116 u v M ∧ candidate114 u v x (precision116 u v M) :=
  decision116 hu hv hc hne hm hd he

example {D m : ℕ} (hD : 0<D) (hm : 0<m)
    (hc : D.Coprime m) (hu : (D+1).Coprime m) :
    ¬centerLift116 D m ↔ twoLift116 D m :=
  mainLift116 hD hm hc hu

example :
    (2:ℕ)^33 ≡ 1 [MOD 161] ∧ 3∣(2:ℕ)^33+160 ∧
      ¬∃ j : ℕ, 2^j ≡1 [MOD 161] ∧ 9∣2^j+160 :=
  missingLift116

example {B M t p b : ℕ} (hM : 0<M) (hB : B∣M)
    (hp : p.Prime) (hpM : ¬p∣M) (hb : 0<b) (hb2 : p=2 → 2≤b)
    (ha : moveLift116 B M t p b)
    (hs : screen114 B (M*p^b) t) (k : ℕ) :
    screen114 B (M*p^k) t :=
  screenLift116 hM hB hp hpM hb hb2 ha hs k

example {n D m s : ℕ} (hm : Odd m) (hc : D.Coprime m)
    (hs : n ≡ 1 [MOD s]) (hs' : D^2 ≡ 1 [MOD s]) (hd : m∣n+D)
    (h B : ℕ) : ∃ j : ℕ, B≤j ∧ n^(m^h)*D^(2*j) ≡ 1 [MOD s] ∧
       m^h ∣ n^(m^h)*D^(2*j)+D :=
  oddLift116 hm hc hs hs' hd h B

example {u v m M x : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hm : m∣M) (hl : layer114 u v M x)
    (hD : transmitFamily116 u v m (fun p => p∣u-v+(v-u)))
    (hE : ∀ l : ℕ, l.Prime → l∣2*u+v →
      transmitFamily116 u v m (fun p => p∣2*u+v ∧ p≠l)) : m∣2*u :=
  omitFamily116 hv hM hd hm hl hD hE

example {u v m : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hm : 0<m) (hbad : ¬ m∣2*u)
    (hD : transmitFamily116 u v m (fun p => p∣u-v+(v-u)))
    (hE : ∀ l : ℕ, l.Prime → l∣2*u+v →
      transmitFamily116 u v m (fun p => p∣2*u+v ∧ p≠l)) :
    ¬ match113 u v :=
  excludeFamily116 hu hv hc hm hbad hD hE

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
      R=Nat.lcm B k ∧ x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ 6≤g ∧
      ∀ M : ℕ, M.Coprime (pool114 u v) → M∣y-x →
        M∣g*(H/F) ∧ M*M.gcd (x+1)∣(g^2/C)*(H/F) ∧
        u^2*M*g<2*R ∧ 3*u^2*M<R ∧
        u^2*M*M.gcd (x+1)<4*A*B ∧ u^2*M*M.gcd (x+1)<2*A*k :=
  outerGap116 hx hxy hs hu hv hc he

example {W : ℕ} (u v : ℕ) (hw : 0<W) :
    supported114 W (packet116 u v W) ∧
    ∀ p : ℕ, p.Prime → p∣W → p^(threshold116 u v W p)∣packet116 u v W :=
  packetSpec116 u v hw

example {P W L p h : ℕ} (hP : 0<P) (hW : 0<W)
    (hc : P.Coprime W) (hs : supported114 W L) (hp : p.Prime) (hd : p∣W) :
    let A := P * outside116 W p
    let M := P^h * outside116 L p
    0<A ∧ (¬p∣A) ∧ 0<M ∧ M∣A^M ∧ M*p^(L.factorization p)=P^h*L :=
  outsideSpec116 (h:=h) hP hW hc hs hp hd

example {S : Type*} [CommRing S] (X Y u v : S)
    (he : v*(Y-X)=u*X*(X^2-1))
    (h0 : (Y-1)^4=(X-1)^4) (h1 : Y^4=X^4) (h2 : (Y+1)^4=(X+1)^4) :
    48*(u-v)*(Y-X)=0 :=
  quarticGap116 X Y u v he h0 h1 h2

example {x y i m f : ℕ}
    (h : num112 x y i^f ≡ den112 x y i^f [MOD m]) :
    (y+i)^f ≡ (x+i)^f [MOD m] :=
  unscaleGap116 h

example {x y u v m f : ℕ} (hxy : x<y)
    (he : v*(y-x)=u*block95 x) (hm : m.Coprime (48*(u-v+(v-u))))
    (hf : 0<f) (hf' : f≤4)
    (hp : ∀ i : ℕ, i≤2 → num112 x y i^f ≡ den112 x y i^f [MOD m]) :
    m ∣ y-x :=
  powerGap116 hxy he hm hf hf' hp

example {a b r d v u : ℕ}
    (er : r=25253+135720*(a+2*b))
    (ed : d=12541+135720*b)
    (ev : v=1039021+8459880*a+11129040*b)
    (eu : u=1841645+8459880*a+19815120*b)
    (hr : r.Prime) (hd : d.Prime) (hv : v.Prime) :
    u.Coprime v ∧ 1885∣u ∧ u-v=64*d ∧ 2*u+v=11*17*r ∧ d ≡ u [MOD 8] ∧
      ¬3∣pool114 u v ∧ coverFamily116 u v ∧ ¬match113 u v :=
  progressionFamily116 er ed ev eu hr hd hv

example : ¬match113 1841645 1039021 :=
  exampleFamily116

example {u v W L p : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) (hs : supported114 W L)
    (hp : p.Prime) (hd : p∣W) (hb : p^(threshold116 u v W p)∣L)
    (hl : passes116 u v L) : passes116 u v (L*p) :=
  propagate116 hu hv hc hne hw hco hs hp hd hb hl

example {u v A p M N s z : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hm : 0<M) (hdm : pool114 u v∣M) (hdiv : M∣A^s)
    (hn : 0<N) (hk : (pool114 u v)^(precision116 u v M+2)∣N)
    (hcap : M*p^(capLift116 u v A p)∣N) (hl : layer114 u v N z) :
    (∃ x : ℕ, x≤span116 u v M ∧ candidate114 u v x (precision116 u v M)) ∨
      ∀ d : ℕ, layer114 u v (M*p^d) z :=
  raise116 hu hv hc hne ha hd hp hpA hm hdm hdiv hn hk hcap hl

example {u v A p : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A) :
    (∀ k : ℕ, 0<k → ∃ z : ℕ, layer114 u v (A^k*p^(capLift116 u v A p)) z) ↔
    (∀ h : ℕ, 0<h → ∃ z : ℕ, ∀ d : ℕ, layer114 u v (A^h*p^d) z) :=
  cutoff116 hu hv hc hne ha hd hp hpA

example {u v M N K z w : ℕ} (hN : 0<N)
    (hd : pool114 u v∣N) (hv : 0<v)
    (hm : ∀ q : ℕ, q.Prime → q∣N → q∣M)
    (hk : ∀ q : ℕ, q.Prime → q∣N → q∣K)
    (hz : z ≡ w [MOD v*K]) (hl : layer114 u v M z)
    (hs : ∀ i : ℕ, i≤2 → screen114 (base114 u v i) N (target114 w u v i)) :
    layer114 u v N w :=
  changeLayer116 hN hd hv hm hk hz hl hs

example {u v A p b d z w : ℕ} (hA : 0<A) (hd : pool114 u v∣A)
    (hp : p.Prime) (_hpA : ¬p∣A) (hv : 0<v) (hb : 0<b) (_hk : 0<d)
    (hz : z ≡ w [MOD v*(A*p)]) (hl : layer114 u v (A*p^b) z)
    (hs : ∀ i : ℕ, i≤2 → screen114 (base114 u v i) (A*p^d) (target114 w u v i)) :
    layer114 u v (A*p^d) w :=
  rebuild116 hA hd hp _hpA hv hb _hk hz hl hs

example {u v M N z : ℕ} (hM : 0<M) (hd : pool114 u v∣M) (hm : M∣N)
    (hn : 0<N) (hl : layer114 u v N z) : layer114 u v M z :=
  down116 hM hd hm hn hl

example {u v z a b r T : ℕ} (hu : 0<u) (hv : 0<v)
    (hne : u≠v) (hr : 0<r) (hl : layer114 u v ((pool114 u v)^r) z)
    (ha : a ≡ poly112 z u v 0 [MOD 2*u*(v*(pool114 u v)^r)])
    (hb : b ≡ poly112 z u v 2 [MOD 2*u*(v*(pool114 u v)^r)])
    (ht : a+b≤T) (hs : height116 u T<2^r) :
    ∃ x : ℕ, x≤T ∧ candidate114 u v x r :=
  recover116 hu hv hne hr hl ha hb ht hs

example {u v A k r : ℕ} (hd : pool114 u v∣A) (hk : r+2≤k) :
    2*u*(v*(pool114 u v)^r)∣A^k :=
  centerDiv116 hd hk

example {u v M w z i : ℕ} (hv : 0<v)
    (hz : z+w+2 ≡ 0 [MOD v*M]) (hi : i≤2) :
    target114 z u v (2-i) ≡ target114 w u v i [MOD M] :=
  targetReflect116 (u:=u) hv hz hi

example {M w z : ℕ} (hz : z+w+2 ≡ 0 [MOD M]) :
    block95 z + block95 w ≡ 0 [MOD M] :=
  blockReflect116 hz

example {p y x i : ℕ} (hi : i≤2) (h : x+y+2 ≡ 0 [MOD p]) :
    p∣y+i ↔ p∣x+(2-i) :=
  dvdReflect116 hi h

example {u v M w z : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hz : z+w+2 ≡ 0 [MOD v*M]) (hl : layer114 u v M z) : layer114 u v M w :=
  reflect116 hv hM hd hz hl

example {u v A k z i L : ℕ} {n : ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hk : precision116 u v L + 2 ≤ k)
    (hl : layer114 u v (A^k) z)
    (hn : ∀ j : ℕ, j≤2 → supported114 (base114 u v j) (n j) ∧
      n j ≡ target114 z u v j [MOD A^k])
    (hi : i≤2) (hs : n i≤L) :
    ∃ x : ℕ, x≤span116 u v L ∧ candidate114 u v x (precision116 u v L) :=
  rigid116 hu hv hc hne ha hd hk hl hn hi hs

example {B n M t : ℕ} (hm : 0<M) (hn : supported114 B n)
    (ht : n ≡ t [MOD M]) (hd : ¬n∣M) :
    ∃ q : ℕ, saturatedLift116 B M t q :=
  saturate116 hm hn ht hd

example {A k B n : ℕ} (ha : 0<A) (hb : B∣A)
    (hn : supported114 B n) (hl : n.gcd (A^k)<2^k) : n∣A^k :=
  smallGcd116 ha hb hn hl

example {s n a : ℕ} (h3 : n ≡ a [MOD 3]) (hs : n ≡ a [MOD s])
    (ha : agreeFamily116 s a) : agreeFamily116 s n :=
  congrFamily116 h3 hs ha

example {s n : ℕ} (hs : 2<s) (hn : 0<n)
    (hp : ∀ p : ℕ, p.Prime → p∣n → agreeFamily116 s p) : agreeFamily116 s n :=
  signsFamily116 hs hn hp

example {s u v : ℕ} {Q : ℕ → Prop} (hv : 0<v) (hs : 2<s) (hd : s∣u)
    (hp : ∀ p : ℕ, p.Prime → p∣v ∨ Q p → agreeFamily116 s p) :
    transmitFamily116 u v 3 Q :=
  signFamily116 hv hs hd hp

example {D m : ℕ} (hD : 0<D) (hm : Odd m) (hc : D.Coprime m) :
    centerLift116 D m ↔
      ∀ h B : ℕ, ∃ n : ℕ, supported114 D n ∧ D^B∣n ∧
        n ≡ 1 [MOD D+1] ∧ m^h∣n+D :=
  deepLift116 hD hm hc

example {D m : ℕ} (hD : 0<D) (hm : 0<m)
    (hc : D.Coprime m) (hu : (D+1).Coprime m) :
    centerLift116 D m ↔ (-1 : (ZMod ((D+1)*m))ˣ) ∈ image114 ((D+1)*m) D :=
  signLift116 hD hm hc hu

example {u v A p : ℕ} (hA : 0<A) (hd : pool114 u v∣A)
    (hp : p.Prime) (hpA : ¬p∣A) (ht : ¬p∣A.totient)
    (hw : ∀ q : ℕ, q.Prime → q∣(u-v+(v-u))*(2*u+v) → ¬ q^(p-1) ≡ 1 [MOD p^2]) :
    capLift116 u v A p=1 :=
  simple116 hA hd hp hpA ht hw

example {u v A p : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (ht : ¬p∣A.totient)
    (hw : ∀ q : ℕ, q.Prime → q∣(u-v+(v-u))*(2*u+v) → ¬ q^(p-1) ≡ 1 [MOD p^2]) :
    (∀ k : ℕ, 0<k → ∃ z : ℕ, layer114 u v (A^k*p) z) ↔
    (∀ h : ℕ, 0<h → ∃ z : ℕ, ∀ d : ℕ, layer114 u v (A^h*p^d) z) :=
  single116 hu hv hc hne ha hd hp hpA ht hw

example {u v A M p h z : ℕ} (hA : 0<A) (hd : pool114 u v ∣ A)
    (hM : 0<M) (hdiv : M∣A^h) (hdM : pool114 u v ∣ M)
    (hp : p.Prime) (hpA : ¬p∣A) (ho : Odd p)
    (hs : ∀ i : ℕ, i≤2 → ∃ q : ℕ, saturatedLift116 (base114 u v i) M
      (target114 z u v i) q)
    (hl : layer114 u v (M*p^(capLift116 u v A p)) z) (d : ℕ) :
    layer114 u v (M*p^d) z :=
  coverLift116 hA hd hM hdiv hdM hp hpA ho hs hl d

example {u v A p h z : ℕ} (hA : 0<A) (hd : pool114 u v ∣ A)
    (hp : p.Prime) (hpA : ¬p∣A) (ho : Odd p) (hh : 0<h)
    (hs : ∀ i : ℕ, i≤2 → ∃ q : ℕ, saturatedLift116 (base114 u v i) (A^h)
      (target114 z u v i) q)
    (hl : layer114 u v (A^h*p^(capLift116 u v A p)) z) (d : ℕ) :
    layer114 u v (A^h*p^d) z :=
  uniformLift116 hA hd hp hpA ho hh hs hl d

example {u v i n z M : ℕ} (ht : n ≡ target114 z u v i [MOD M]) :
    value116 z u v i n ≡ poly112 z u v i [MOD M] :=
  valueEq116 ht

example {u v i n z M : ℕ} (hc : u.Coprime v) (hd : u∣M)
    (ht : n ≡ target114 z u v i [MOD M]) : u.Coprime (value116 z u v i n) :=
  valueUnit116 hc hd ht

example {u v i n z L : ℕ} (hv : 0<v) (hn : n≤L) :
    value116 z u v i n ≤ v*L :=
  valueLe116 (z:=z) (u:=u) (i:=i) hv hn

example {u v M z : ℕ} (hm : 0<M) (hd : pool114 u v∣M)
    (hl : layer114 u v M z) :
    ∃ n : ℕ → ℕ, ∀ i : ℕ, i≤2 →
      supported114 (base114 u v i) (n i) ∧ n i ≡ target114 z u v i [MOD M] :=
  values116 hm hd hl

example {x y u v M : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    (hm : 0<M) (hd : pool114 u v∣M)
    (hf : ∀ f : triple116 u v, anchors116 u v f → ¬rooted116 u v f M) :
    ∃ i : ℕ, i≤2 ∧ num112 x y i∣M ∧
      u*(x*(x+1))+v ≤ (v/den112 x y i)*num112 x y i ∧
      (v/den112 x y i)*num112 x y i ≤ v*M :=
  tight116 hx hxy hs hu hv hc he hm hd hf

example {u v m x a b i : ℕ} (hi : i=0 ∨ i=2)
    (ha : a ≡ poly112 x u v i [MOD m]) (hb : b ≡ poly112 x u v 1 [MOD m]) :
    relationPair116 u v m a b :=
  edgePair116 hi ha hb

example {b : ℕ} (hb : b=5 ∨ b=2 ∨ b=6710887) (k : ℕ) :
    (b^6)^(k%23) ≡ (b^6)^k [MOD 6533] :=
  cyclePair116 hb k

example {b : ℕ} (hb : b=5 ∨ b=6710887) (i j : Fin 23)
    (h : relationPair116 16777217 1 6533 ((b^6)^i.val) ((2^6)^j.val)) :
    i.val=0 ∧ j.val=0 :=
  testPair116 hb i j h

example {M x : ℕ} (hm : 0<M) (hd : pool114 16777217 1∣M)
    (he : 6533∣M) : ¬layer114 16777217 1 M x :=
  failPair116 (x:=x) hm hd he

example {b n : ℕ} (hb : b=2 ∨ b=5 ∨ b=6710887)
    (hn : b^n ≡ 1 [MOD 97]) : 6∣n :=
  sixthPair116 hb hn

example {b n : ℕ} (hn : 0<n)
    (hs : ∀ p : ℕ, p.Prime → p∣n → p=b) : ∃ k : ℕ, n=b^k :=
  purePair116 hn hs

example {M x : ℕ} (hm : 0<M) (hd : pool114 16777217 1∣M)
    (he : 6533∣M) (hl : layer114 16777217 1 M x) (i : ℕ) (hi : i≤2) :
    ∃ b k : ℕ, (if i=1 then b=2 else b=5 ∨ b=6710887) ∧
      (b^6)^k ≡ poly112 x 16777217 1 i [MOD 6533] :=
  forcePair116 hm hd he hl i hi

example {p : ℕ} (hp : p=47 ∨ p=139) (n : ℕ) (hn : 0<n)
    (neutral : ∀ {i b : ℕ}, b^i ≡ 1 [MOD 97] → (b=5 ∨ b=2 ∨ b=6710887) →
      24*n ≤ i → ∀ j : ℕ, ∃ k : ℕ, 0<k ∧
        b^k ≡ b^i [MOD (pool114 16777217 1)^n] ∧ b^k ≡ (b^6)^j [MOD 6533]) :
    ∃ z : ℕ, layer114 16777217 1 ((pool114 16777217 1)^n*p) z :=
  gluePair116 hp n hn neutral

example {M : ℕ} (hd : pool114 16777217 1∣M)
    (hs : supported114 (pool114 16777217 1*6533) M) :
    (∃ z : ℕ, layer114 16777217 1 M z) ↔ ¬6533∣M :=
  mainPair116 hd hs

example {n i b : ℕ} (hh : 0 < n) (hi : b^i ≡ 1 [MOD 97])
    (hb : b=5 ∨ b=2 ∨ b=6710887) (hbig : 24*n ≤ i) (j : ℕ) :
    ∃ k : ℕ, 0 < k ∧ b^k ≡ b^i [MOD (pool114 16777217 1)^n] ∧
      b^k ≡ (b^6)^j [MOD 6533] :=
  neutralPair116 hh hi hb hbig j

example {p : ℕ} (hp : p=47 ∨ p=139) (h : ℕ) (hh : 0<h) :
    ∃ z : ℕ, ∀ d : ℕ, layer114 16777217 1 ((pool114 16777217 1)^h*p^d) z :=
  passPair116 hp h hh

example {P b r s n i a l M : ℕ} (hP : 0 < P) (ha : 0 < a) (hl : 0 < l)
    (hprod : P=b^r*s) (hunit : b.Coprime s)
    (hprime : P.Coprime l) (hφ : P.totient.Coprime l)
    (hord : b^(a*l) ≡ 1 [MOD M]) (hi : a ∣ i) (hpos : 0 < i) (hbig : r*n ≤ i)
    (j : ℕ) : ∃ k : ℕ, 0 < k ∧ b^k ≡ b^i [MOD P^n] ∧ b^k ≡ (b^a)^j [MOD M] :=
  patchPair116 hP ha hl hprod hunit hprime hφ hord hi hpos hbig j

example {p : ℕ} (hp : p=47 ∨ p=139) :
    (∀ k : ℕ, 0<k → ∃ z : ℕ, layer114 16777217 1 ((pool114 16777217 1)^k*p) z) ↔
    (∀ h : ℕ, 0<h → ∃ z : ℕ, ∀ d : ℕ, layer114 16777217 1 ((pool114 16777217 1)^h*p^d) z) :=
  singlePair116 hp

example : (pool114 16777217 1).totient=3718863383598301446144 :=
  totPair116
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
    print(f'PASS. {sum(n.endswith("116") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 116 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
