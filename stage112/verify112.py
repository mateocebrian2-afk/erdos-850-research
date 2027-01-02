#!/usr/bin/env python3
"""Build a closed graph of Stage 90–112 source files and audit Stage 112.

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
roots = ['Main112','FiniteAlt112']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('112')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111','112')):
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
    if n.endswith('112') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('112'):
            names += ['Stage112.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 4096

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    u≠v ∧ (u-v+(v-u)).gcd (2*u+v) ∣ 3 ∧
    ((∃ k : ℕ, 124≤k ∧ u*k<4*v ∧ (4*v-u*k)*(x+1)^2=k*(v-u) ∧
      4*(x+1)^3=(y+1)*k ∧ (4∣k ∨ 1159≤k)) ∨
     (∃ q a z : ℕ, q.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization q=2*a ∧
      x+1=q^a*z ∧ ¬q∣z ∧ u*z^2+(v-u)/q^(2*a) ≡ (u-v)/q^(2*a) [MOD q^(if q=2 then 3 else 1)] ∧
      q∣num112 x y 1 ∧
      (∀ i : ℕ, i=0 ∨ i=2 → (poly112 x u v i ≡ v [MOD q^a]) ∧
        ¬poly112 x u v i ≡ v [MOD q^(a+1)]) ∧
      (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p≠r ∧ p≠q ∧ r≠q ∧
        p∣num112 x y 0 ∧ r∣num112 x y 2 ∧ p*r∣2*u+v ∧
        (p=3 ∨ r=3 → 9∣2*u+v ∧ ∃ c : ℕ, c^2+4*u*v ≡ u^2 [MOD 729])) ∧
      (∃ l h : ℕ, l.Prime ∧ h.Prime ∧ l∣v*(2*u+v) ∧ h∣v*(2*u+v) ∧
        (l=h → l=2 ∧ 2∣v) ∧ ¬l^(q-1) ≡ 1 [MOD q^(a+1)] ∧
        ¬h^(q-1) ≡ 1 [MOD q^(a+1)]))) :=
  main112 hx hxy hs hu hv hc he

example {u v : ℕ} (hc : u.Coprime v) :
    (u-v+(v-u)).gcd (2*u+v) ∣ 3 :=
  gcd112 hc

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    u≠v ∧
    ((∃ k : ℕ, 124≤k ∧ u*k<4*v ∧ (4*v-u*k)*(x+1)^2=k*(v-u) ∧
      4*(x+1)^3=(y+1)*k ∧ (4∣k ∨ 1159≤k)) ∨
     (∃ p a z : ℕ, p.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization p=2*a ∧
      x+1=p^a*z ∧ ¬p∣z ∧ u*z^2+(v-u)/p^(2*a) ≡ (u-v)/p^(2*a) [MOD p^(if p=2 then 3 else 1)])) :=
  globalThree112 hx hxy hs hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hsize : ¬y+1∣4*(x+1)^3) :
    ∃ p a z : ℕ, p.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization p=2*a ∧
      x+1=p^a*z ∧ ¬p∣z ∧
      u*z^2+(v-u)/p^(2*a) ≡ (u-v)/p^(2*a) [MOD p^(if p=2 then 3 else 1)] :=
  fastThree112 hx hxy hs hu hv hc he hsize

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : y+1∣4*(x+1)^3) :
    ∃ k : ℕ, 124≤k ∧ 4*(x+1)^3=(y+1)*k ∧ (4∣k ∨ 1159≤k) ∧
      ∀ p : ℕ, p.Prime → p∣x*(x+2) → p∣k-4 :=
  slowThree112 hx hxy hs hd

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) :
    ∃ p r : ℕ, rise106 x y 0 p 1 ∧ rise106 x y 2 r 1 ∧ p≠r ∧
      p*r∣2*u+v ∧ (p=3 ∨ r=3 → 9∣2*u+v) ∧
      (∀ q : ℕ, q.Prime → q∣x+1 → p≠q ∧ r≠q) ∧
      ∃ q : ℕ, rise106 x y 1 q 1 ∧ q∣u-v+(v-u) :=
  outer112 hx hxy hs hv he

example {x y u v k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) (hsize : k≤5 ∨ 3^k*(x+2)<y) :
    ∃ p r : ℕ, rise106 x y 0 p 1 ∧ rise106 x y 2 r 1 ∧ p≠r ∧
      p*r∣2*u+v ∧ (p=3 ∨ r=3 → 9∣2*u+v ∧
        ∃ z : ℕ, z^2+4*u*v ≡ u^2 [MOD 3^(k+1)]) ∧
      ∀ q : ℕ, q.Prime → q∣x+1 → p≠q ∧ r≠q :=
  pairOuter112 hx hxy hs hv he hsize

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (_hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (_hu : 0<u) (_hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {i : ℕ} (hi : i≤2) :
    let d := den112 x y i
    let n := num112 x y i
    0<d ∧ d<n ∧ d.Coprime n ∧ d∣x+i ∧ n∣y+i ∧ d∣v ∧
      (x+i)*n=(y+i)*d ∧ (v/d)*n=poly112 x u v i ∧ n ≡ d [MOD u] :=
  row112 hx hxy _hs _hu _hv hc he hi

example {x y i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hp : p.Prime) :
    p∣num112 x y i ↔ rise106 x y i p 1 :=
  numPrime112 hx hxy hs hi hp

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {i p : ℕ} (hi : i≤2)
    (hp : p.Prime) (hpn : p∣num112 x y i) :
    p∣x+i ∧ p∣y+i ∧ (i=1 → p∣u-v+(v-u)) ∧ (i≠1 → p∣2*u+v) :=
  support112 hx hxy hs hu hv hc he hi hp hpn

example {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hj : j≤2) (hne : i≠j) :
    (num112 x y i).Coprime (num112 x y j) ∧ (den112 x y i).Coprime (den112 x y j) :=
  separate112 hx hxy hs hi hj hne

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    let D := den112 x y 0 * den112 x y 1 * den112 x y 2
    v=D ∨ v=2*D :=
  denom112 hx hxy hs hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {i j p : ℕ} (hi : i≤2) (hj : j≤2)
    (hne : i≠j) (hp : p.Prime) (hp2 : p≠2) (hd : p∣num112 x y j * den112 x y j) :
    num112 x y i ≡ den112 x y i [MOD p] :=
  crossRow112 hx hxy hs hu hv hc he hi hj hne hp hp2 hd

example {x u v p a z : ℕ}
    (hp : p.Prime) (ha : 0<a) (hx : x+1=p^a*z) (hz : ¬p∣z) (hu : ¬p∣u) :
    let A := poly112 x u v 0
    let C := poly112 x u v 2
    A ≡ v+u*(x+1) [MOD p^(2*a)] ∧ C+u*(x+1) ≡ v [MOD p^(2*a)] ∧
    (∀ i : ℕ, i=0 ∨ i=2 → (poly112 x u v i ≡ v [MOD p^a]) ∧
       ¬poly112 x u v i ≡ v [MOD p^(a+1)]) :=
  digits112 hp ha hx hz hu

example {Z v q a f : ℕ} (hq : q.Prime) (ha : 0<a)
    (hlt : v<Z) (hunit : ¬q∣v) (hf : 0<f) (hfn : ¬q∣f) (h2 : q=2 → f=1)
    (hlo : Z ≡ v [MOD q^a]) (hhi : ¬Z ≡ v [MOD q^(a+1)]) :
    Z^f ≡ v^f [MOD q^a] ∧ ¬Z^f ≡ v^f [MOD q^(a+1)] :=
  sharp112 hq ha hlt hunit hf hfn h2 hlo hhi

example {v q a f t w n : ℕ} (hq : q.Prime) (ha : 0<a)
    (hn : 0<n) (_ht : 0<t) (hlt : v<w*n) (hunit : ¬q∣v)
    (hf : 0<f) (hfn : ¬q∣f) (h2 : q=2 → f=1)
    (hlo : w*n ≡ v [MOD q^a]) (hhi : ¬w*n ≡ v [MOD q^(a+1)])
    (hfix : ∀ p : ℕ, p.Prime → p∣n → p^(t*f) ≡ 1 [MOD q^(a+1)]) :
    let z := w*rep112 n t
    z^f ≡ v^f [MOD q^a] ∧ ¬z^f ≡ v^f [MOD q^(a+1)] :=
  project112 hq ha hn _ht hlt hunit hf hfn h2 hlo hhi hfix

example {n t m f : ℕ} (hn : 0<n) (_ht : 0<t) (hf : 0<f)
    (hm : m.Prime ∨ n.Coprime m) (hd : m.totient ∣ t*f) :
    (rep112 n t)^f ≡ n^f [MOD m] :=
  residue112 hn _ht hf hm hd

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {t p : ℕ} (ht : 0<t) (hp : p.Prime) (hd : p-1∣t) :
    ∀ i : ℕ, i≤2 →
      let d := den112 x y i
      let r := rep112 (num112 x y i) t
      (v/d)*r ≡ poly112 x u v i [MOD p] ∧
      (x+i)*r ≡ (y+i)*d [MOD p] ∧ (p∣x+i ↔ p∣y+i) :=
  finiteRows112 hx hxy hs hu hv hc he ht hp hd

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {q a z i : ℕ} (hq : q.Prime)
    (ha : 0<a) (hxq : x+1=q^a*z) (hz : ¬q∣z) (huq : ¬q∣u) (hvq : ¬q∣v)
    (hi : i=0 ∨ i=2) :
    ∃ p : ℕ, p.Prime ∧ p∣num112 x y i*den112 x y i ∧ p∣x+i ∧
      p∣v*(2*u+v) ∧ ¬p^(q-1) ≡ 1 [MOD q^(a+1)] :=
  witness112 hx hxy hs hu hv hc he hq ha hxq hz huq hvq hi

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ g d n H L Q : ℕ, 0<g ∧ 0<d ∧ d<n ∧ 0<H ∧ 0<L ∧ 0<Q ∧
      d.Coprime n ∧ d.Coprime L ∧ H.Coprime g ∧
      x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ v=d*L ∧ x*(x+2)=L*H ∧
      y*(y+2)=Q*H ∧ Q=L+u*(n+d)*g^2 ∧
      d^2*Q=L*n^2+u*(n+d) ∧ u*d^2*g^2+v=L*n+u :=
  modelAlt112 hx hxy hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ g d n H L Q : ℕ, 0<g ∧ 0<d ∧ d<n ∧ 0<H ∧ 0<L ∧ L<Q ∧
      d.Coprime n ∧ d.Coprime L ∧ H.Coprime g ∧
      x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ v=d*L ∧ x*(x+2)=L*H ∧
      y*(y+2)=Q*H ∧ Q=L+u*(n+d)*g^2 ∧
      d^2*Q=L*n^2+u*(n+d) ∧ u*d^2*g^2+v=L*n+u ∧
      d*Q=2*u+v+u*H*(2*L+d*u*g^2) ∧ d*Q=u+n*(u*d*g^2+L) ∧
      (∀ p : ℕ, p.Prime → (p∣d ∨ p∣n) → p∣g) ∧
      (∀ p : ℕ, p.Prime → (p∣L ∨ p∣Q) → p∣H) ∧
      (∀ p : ℕ, p.Prime → p∣n → p∣u-v+(v-u)) ∧
      (∀ p : ℕ, p.Prime → p∣Q → p∣2*u+v) :=
  supportAlt112 hx hxy hs hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ d L n q a : ℕ, 0<d ∧ 0<L ∧ d<n ∧ v=d*L ∧ d.Coprime L ∧ d.Coprime n ∧
      (y+1)*d=(x+1)*n ∧ (∀ p : ℕ, p.Prime → p∣n → p∣u-v+(v-u)) ∧
      n ≡ d [MOD u*radAlt112 L] ∧
      L*n+u ≡ v [MOD (d*radAlt112 (d*n))^2] ∧
      q.Prime ∧ ¬q∣d ∧ 0<a ∧ q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) ∧
      n ≡ d [MOD u*q^a] ∧ ¬q^(a+1)∣n-d ∧
      (2*v+u)*n+u*d ≡ v*d [MOD q^(a+1)] :=
  dualAlt112 hx hxy hs hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ d L q a t : ℕ, 0<d ∧ 0<L ∧ v=d*L ∧ d.Coprime L ∧
      q.Prime ∧ ¬q∣d ∧ 0<a ∧ q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) ∧
      0<t ∧ t∣(u-v+(v-u))^(modulusAlt112 u d L q a).totient ∧
      t ≡ d [MOD u*radAlt112 L] ∧ L*t+u ≡ v [MOD (d*radAlt112 d)^2] ∧
      t ≡ d [MOD u*q^a] ∧ ¬t ≡ d [MOD q^(a+1)] ∧
      (2*v+u)*t+u*d ≡ v*d [MOD q^(a+1)] :=
  finiteAlt112 hx hxy hs hu hv hc he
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
    print(f'PASS. {sum(n.endswith("112") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 112 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
