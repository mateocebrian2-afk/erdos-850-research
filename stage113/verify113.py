#!/usr/bin/env python3
"""Build a closed graph of Stage 90–113 source files and audit Stage 113.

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
roots = ['Contrast113']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('113')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111','112','113')):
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
    if n.endswith('113') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('113'):
            names += ['Stage113.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 4096

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) :
    match113 u v ↔ ∃ d L n Q H g a b : ℕ, Test113 u v d L n Q H (g^2) ∧
      (∀ p : ℕ, p.Prime → p∣n → p∣u-v+(v-u)) ∧
      (∀ p : ℕ, p.Prime → p∣Q → p∣2*u+v) ∧
      a∣n ∧ b∣Q ∧ d^2*g^2≤a*b ∧ L*H<a*b ∧ lifts113 u d n Q (g^2) a b :=
  main113 hu hv hc

example {u : ℕ} (hu : u ≡ 115 [MOD 121]) (n B : ℕ) :
    ∃ i : ℕ, B ≤ i ∧
      (u-1)^(10*i) ≡ 1 [MOD u] ∧
      11^n ∣ ((u-1)^(10*i))^2+u*((u-1)^(10*i)+1) :=
  persist113 hu n B

example {u v m r : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hle : v≤31*u) (h13 : 13∣u) (hD : u-v+(v-u)=64*m)
    (hm : Squarefree m)
    (hbad : ∀ p : ℕ, p.Prime → p∣v*(2*u+v) → p=r ∨ paired113 13 16 11 11 p) :
    ¬ match113 u v :=
  exclude113 hu hv hc hle h13 hD hm hbad

example {p j : ℕ} (hp : p.Prime) (hj : p=7273+13312*j)
    (hm : Squarefree (625+1144*j)) :
    ¬ match113 (40001+73216*j) 1 :=
  progression113 hp hj hm

example {p j u : ℕ} (hp : p.Prime) (hj : p=60521+146432*j)
    (hu : u=332865+805376*j) (hm : Squarefree (5201+12584*j)) :
    ¬ match113 u 1 ∧ 2*u+1=11*p ∧ u ≡ 65 [MOD 512] ∧ p ≡ 9 [MOD 16] ∧
    ∀ n B : ℕ, ∃ i : ℕ, B ≤ i ∧ (u-1)^(10*i) ≡ 1 [MOD u] ∧
      11^n ∣ ((u-1)^(10*i))^2+u*((u-1)^(10*i)+1) :=
  contrast113 hp hj hu hm

example {u d n L H Q z a b : ℕ}
    (hd : 0<d) (hcn : d.Coprime n)
    (en : n=d+u*H) (eq : Q=L+u*(n+d)*z)
    (ha : a∣n) (hb : b∣Q) (hab : a.Coprime b)
    (hsize : d^2*z≤a*b ∧ L*H<a*b) (hz : 0<z) :
    (d*Q ≡ u [MOD a] ∧ n^2*z ≡ 1 [MOD b]) ↔
      (d^2*z=L*H+1 ∧ n^2*z=Q*H+1) :=
  join113 hd hcn en eq ha hb hab hsize hz

example {u v d L n Q H z : ℕ} (hu : 0<u)
    (t : Test113 u v d L n Q H z) :
    n.Coprime Q ∧ d^2*z<n*Q ∧ L*H<n*Q :=
  budget113 hu t

example {u v d L n Q H z : ℕ} (hu : 0<u)
    (t : Test113 u v d L n Q H z) :
    lifts113 u d n Q z n Q ↔ (d^2*z=L*H+1 ∧ n^2*z=Q*H+1) :=
  exact113 hu t

example {u v d L n Q H z a b : ℕ} (hu : 0<u)
    (t : Test113 u v d L n Q H z) (ha : a∣n) (hb : b∣Q)
    (hl : lifts113 u d n Q z a b) (hf : ¬lifts113 u d n Q z n Q) :
    a*b<d^2*z ∨ a*b≤L*H :=
  partial113 hu t ha hb hl hf

example {u v d L n Q H g : ℕ} (hu : 0<u)
    (t : Test113 u v d L n Q H (g^2)) (h : lifts113 u d n Q (g^2) n Q) :
    ∃ x y : ℕ, 0<x ∧ x<y ∧ x+1=d*g ∧ y+1=n*g ∧
      (∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) ∧ v*(y-x)=u*block95 x :=
  recover113 hu t h

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ d L n Q H g : ℕ, Test113 u v d L n Q H (g^2) ∧
      x+1=d*g ∧ y+1=n*g ∧
      (∀ p : ℕ, p.Prime → p∣n → p∣u-v+(v-u)) ∧
      (∀ p : ℕ, p.Prime → p∣Q → p∣2*u+v) ∧
      lifts113 u d n Q (g^2) n Q :=
  data113 hx hxy hs hu hv hc he

example {m A : ℕ} (hm : 0<m) (h : m≤A*(2+Nat.log 2 m)) :
    m≤A*(2*Nat.log 2 A+8) :=
  invert113 hm h

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y) (hu : 0<u)
    (hv : 0<v) (he : v*(y-x)=u*block95 x) :
    y+2<2^(3*(Nat.log 2 x+2)+Nat.log 2 (2*u+v)+1) :=
  estimate113 hx hxy hu hv he

example {x y a b c d : ℕ} (_hx : 0<x) (hxy : x<y)
    (hc : 0<c) (hd : 0<d) (ha : x*a=y*c) (hb : (x+2)*b=(y+2)*d) :
    b*c<a*d ∧ x*(a*d)<(x+2)*(b*c) :=
  close113 _hx hxy hc hd ha hb

example (hlog : logInput113) {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    y+2 < 2^bits113 (2*u+v) :=
  height113 hlog hx hxy hs hu hv hc he

example {n D K : ℕ} (hn : 0<n) (hd : 0<D) (hk : n<2^K)
    (hs : ∀ p : ℕ, p.Prime → p∣n → p∣D) : n∣D^K :=
  cap113 hn hd hk hs

example (hlog : logInput113) {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) :
    let K := bits113 (2*u+v)
    match113 u v ↔ u≠v ∧ ∃ d L n Q H g : ℕ, Test113 u v d L n Q H (g^2) ∧
      n∣(u-v+(v-u))^K ∧ Q∣(2*u+v)^(2*K) ∧ n<2^K ∧ Q<2^(2*K) ∧
      lifts113 u d n Q (g^2) n Q :=
  finite113 hlog hu hv hc

example {s m r t n : ℕ} (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → p∣n → paired113 s m r t p) :
    paired113 s m r t n :=
  total113 hn h

example {s m r t n d : ℕ} (hn : 0<n) (hd : 0<d)
    (hf : follows113 s m r t) (hs : n ≡ d [MOD s]) (hm : ¬n ≡ d [MOD m]) :
    ∃ p : ℕ, p.Prime ∧ p∣n*d ∧ ¬paired113 s m r t p :=
  transfer113 hn hd hf hs hm

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {q a z i s r t : ℕ} (hq : q.Prime) (ha : 0<a)
    (hxq : x+1=q^a*z) (hz : ¬q∣z) (huq : ¬q∣u)
    (hi : i=0 ∨ i=2) (hsu : s∣u) (hf : follows113 s (q^(a+1)) r t) :
    ∃ p : ℕ, p.Prime ∧ p∣num112 x y i*den112 x y i ∧ p∣x+i ∧
      p∣v*(2*u+v) ∧ ¬paired113 s (q^(a+1)) r t p :=
  endpoint113 hx hxy hs hu hv hc he hq ha hxq hz huq hi hsu hf

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {q a z s r t : ℕ} (hq : q.Prime) (ha : 0<a)
    (hxq : x+1=q^a*z) (hz : ¬q∣z) (huq : ¬q∣u)
    (hsu : s∣u) (hf : follows113 s (q^(a+1)) r t) :
    ∃ p l : ℕ, p.Prime ∧ l.Prime ∧ p∣v*(2*u+v) ∧ l∣v*(2*u+v) ∧
      (p=l → p=2 ∧ 2∣x) ∧ ¬paired113 s (q^(a+1)) r t p ∧
      ¬paired113 s (q^(a+1)) r t l :=
  two113 hx hxy hs hu hv hc he hq ha hxq hz huq hsu hf

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ q a : ℕ, q.Prime ∧ 0<a ∧ q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) ∧
      ∀ s r t : ℕ, s∣u → follows113 s (q^(a+1)) r t →
      ∃ p : ℕ, p.Prime ∧ p∣v*(u-v+(v-u)) ∧ p∣x+1 ∧ ¬paired113 s (q^(a+1)) r t p :=
  reverse113 hx hxy hs hu hv hc he

example (L B : ℕ) :
    ∃ k e f u : ℕ, B<k ∧ B<e ∧ B<f ∧ B<u ∧
      2^k = 3135*u+1 ∧
      (∀ p : ℕ, p.Prime → p∣2^k → p∣u-1) ∧
      (u-1).factorization 2 = 6 ∧ u*7^2 ≡ (u-1)/64 [MOD 8] ∧
      3192*u+1 ≡ 1+u*56 [MOD 64] ∧ 3080*u+1+u*56 ≡ 1 [MOD 64] ∧
      (∀ i : ℕ, i=0 ∨ i=2 → (poly112 55 u 1 i ≡ 1 [MOD 8]) ∧
        ¬poly112 55 u 1 i ≡ 1 [MOD 16]) ∧
      reverseProbe113 u (2^k) 11 ∧ reverseProbe113 u (2^k) 19 ∧
      11^L ∣ 3192*u+1 ∧ 19^L ∣ 3080*u+1 ∧
      11^e ≡ 3192*u+1 [MOD (55*56*57)^L] ∧
      19^f ≡ 3080*u+1 [MOD (55*56*57)^L] ∧
      47 ∣ 3192*u+1 ∧ ¬47 ∣ 55 :=
  allProbe113 L B

example (n B : ℕ) (hn : 0<n) (hB : n≤B) :
    ∃ k e f : ℕ, B≤k ∧ B≤e ∧ B≤f ∧
      55*11^e+1 ≡ 56*2^k [MOD 43890^n] ∧ 57*19^f ≡ 56*2^k+1 [MOD 43890^n] ∧
      56*2^k ≡ 1 [MOD 47] ∧ 2^k ≡ 1 [MOD 3135] :=
  powersProbe113 n B hn hB

example {u k : ℕ} (he : 2^k=3135*u+1) : 13∣u :=
  forced13Block113 he

example {k u e f : ℕ} (hk : 0<k) (he : 2^k=3135*u+1)
    (hm : 11^e*19^f ≡ 3192*u+1 [MOD 16] ∨ 11^e*19^f ≡ 3080*u+1 [MOD 16]) :
    ¬ 11^e*19^f ≡ 1 [MOD u] :=
  products113 hk he hm

example {k u R : ℕ} (hk : 0<k) (he : 2^k=3135*u+1)
    (hr : 0<R) (hs : ∀ p : ℕ, p.Prime → p∣R → paired113 13 16 11 11 p)
    (hm : R ≡ 3192*u+1 [MOD 16] ∨ R ≡ 3080*u+1 [MOD 16]) :
    ¬ R ≡ 1 [MOD u] :=
  reject113 hk he hr hs hm

example {u v d n L Q : ℤ}
    (ev : v=d*L) (eq : d^2*Q=L*n^2+u*(n+d)) (k : ℕ) :
    Q ∣ testDual113 u v d n k - (n-d)*(L*(d-n))^k :=
  seriesDual113 ev eq k

example {u v d n L Q H M : ℕ}
    (ev : v=d*L) (eq : d^2*Q=L*n^2+u*(n+d)) (en : n=d+u*H)
    (hM : M∣Q) (hcu : M.Coprime u) (k : ℕ) :
    (M : ℤ) ∣ testDual113 u v d n k ↔ M ∣ L^k*H^(k+1) :=
  exactDual113 ev eq en hM hcu k

example {u v q : ℕ} (hc : u.Coprime v) (hq : q.Prime)
    (hE : q∣2*u+v) (h3 : q≠3) (k : ℕ) :
    ¬ (q : ℤ) ∣ lucasDual113 u v (k+1) :=
  unitDual113 hc hq hE h3 k

example {u v d n L Q H g : ℕ} (hu : 0<u) (hv : 0<v)
    (hd : 0<d) (hl : 0<L) (ev : v=d*L) (en : n=d+u*H)
    (eQ : Q=L+u*(n+d)*g^2) (eq : d^2*Q=L*n^2+u*(n+d)) :
    u*g^2*Nat.gcd Q (L*H^2) < (2*v+u)*Q :=
  gapDual113 hu hv hd hl ev en eQ eq

example {u v d n L Q H g : ℕ} (hu : 0<u) (hv : 0<v)
    (hd : 0<d) (hl : 0<L) (hH : 0<H) (ev : v=d*L) (en : n=d+u*H)
    (eQ : Q=L+u*(n+d)*g^2) (eq : d^2*Q=L*n^2+u*(n+d))
    (hsize : 2*v+u ≤ u*g^2) :
    ∃ p : ℕ, p.Prime ∧ L.factorization p+2*H.factorization p<Q.factorization p :=
  deepDual113 hu hv hd hl hH ev en eQ eq hsize

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ g d n H L Q : ℕ, 6≤g ∧ 0<d ∧ d<n ∧ 0<H ∧ 0<L ∧ L<Q ∧
      x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ v=d*L ∧ d.Coprime L ∧ x*(x+2)=L*H ∧
      y*(y+2)=Q*H ∧ d^2*Q=L*n^2+u*(n+d) ∧
      (∀ p : ℕ, p.Prime → p∣Q → p∣H ∧ p∣2*u+v) ∧
      u*g^2*Nat.gcd Q (L*H^2)<(2*v+u)*Q ∧
      (2*v≤35*u ∨ 2*v+u≤u*g^2 →
        ∃ p : ℕ, p.Prime ∧ L.factorization p+2*H.factorization p<Q.factorization p) ∧
      ∀ M : ℕ, M∣Q → ∃ t : ℕ, 0<t ∧ t∣(u-v+(v-u))^(M*baseDual113 u d L).totient ∧
        t ≡ n [MOD M] ∧ t ≡ d [MOD u*radAlt112 L] ∧ L*t+u ≡ v [MOD (d*radAlt112 d)^2] ∧
        M∣L*t^2+u*(t+d) ∧ ∀ m : ℕ, m∣M → ∀ k : ℕ,
          ((m : ℤ) ∣ testDual113 u v d t k ↔ m∣L^k*H^(k+1)) ∧
          (¬3∣m → ((m : ℤ) ∣ testDual113 u v d t k ↔ m∣L^k*(2*u+v)^(k+1))) :=
  mainDual113 hx hxy hs hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hsize : 2*v≤35*u) :
    ∃ d L q a b t : ℕ, 0<d ∧ 0<L ∧ v=d*L ∧ d.Coprime L ∧ q.Prime ∧ ¬q∣d ∧ 0<a ∧
      q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) ∧ b=L.factorization q+2*a ∧
      0<t ∧ t∣(u-v+(v-u))^(q^(b+1)*baseDual113 u d L).totient ∧
      t ≡ d [MOD u*radAlt112 L] ∧ L*t+u ≡ v [MOD (d*radAlt112 d)^2] ∧
      t ≡ d [MOD u*q^a] ∧ ¬ t ≡ d [MOD q^(a+1)] ∧
      q^(b+1)∣L*t^2+u*(t+d) ∧
      (q:ℤ)^b ∣ testDual113 u v d t 1 ∧
      ¬(q:ℤ)^(b+1) ∣ testDual113 u v d t 1 ∧
      (q:ℤ)^(b+1) ∣ testDual113 u v d t 2 :=
  finiteDual113 hx hxy hs hu hv hc he hsize

example {X b B A s n d k : ℕ} (hX : 1<X) (hs : 0<s) (hd : 0<d)
    (hn : d<n) (hA : 0<A) (hb : b+1=X ∨ X+1=b) (eb : b=A*B)
    (hB : B∣n-d) (hk : k*n=s*d*X^2) (he : d^2*n≤s*X^2)
    (hdv : n∣s*X^2) : min k n≤2*s*A*X :=
  boundSlow113 hX hs hd hn hA hb eb hB hk he hdv

example {x y s k b A B : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : 0<s) (hk : s<k) (e : s*(x+1)^3=(y+1)*k)
    (hb : b=x ∨ b=x+2) (eb : b=A*B) (hB : B∣y-x) :
    (x*(x+2)).gcd (y-x)<2*s*A*(x+1) :=
  liftSlow113 hx hxy hs hk e hb eb hB

example {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ a : ℕ, a≤2 → same98 (x+a) (y+a)) (hd : y+1∣4*(x+1)^3)
    (hij : i+j=2) (hne : i≠j) :
    ¬x+i∣y+i ∧
    (x+j).gcd (y+j)<12*(part95 (x+i) (y+i) 1)^2 ∧
    (x+i)*(x+j).gcd (y+j)<8*(part95 (x+i) (y+i) 1)^2*(x+1) :=
  endpointsSlow113 hx hxy hs hd hij hne

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hslow : y+1∣4*(x+1)^3) :
    ∃ d n g L H r t : ℕ, 0<d ∧ d<n ∧ 0<g ∧ 0<L ∧ 0<H ∧ 0<r ∧ 0<t ∧
      d.Coprime n ∧ d.Coprime L ∧ x+1=d*g ∧ y+1=n*g ∧
      v=d*L ∧ x*(x+2)=L*H ∧ n=d+u*H ∧
      4*g^2=n*r ∧ 4*(v-u)=n*t ∧ d^3*r=4+t*H ∧ 4*L=t+u*d^2*r ∧
      (radAlt112 d)^2∣r ∧ Nat.gcd L H∣t*d+4*u ∧
      t^2*u^3*r*(x*(x+2))^2 < 64*L^5 :=
  exactSlow113 hx hxy hs hu hv hc he hslow

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ a : ℕ, a≤2 → same98 (x+a) (y+a)) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) (hslow : y+1∣4*(x+1)^3) :
    ∃ p q : ℕ, p≠q ∧ drop106 x y 0 p ∧ drop106 x y 2 q ∧
      p^2∣x ∧ q^2∣x+2 ∧ p*q∣v ∧ p*q∣y-x :=
  dropsSlow113 hx hxy hs hv he hslow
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
    print(f'PASS. {sum(n.endswith("113") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 113 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
