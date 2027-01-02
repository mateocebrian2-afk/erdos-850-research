#!/usr/bin/env python3
"""Build a closed graph of Stage 90–111 source files and audit Stage 111.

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
roots = ['Global111','Effective111','SharpGap111','MainBudgetOdd111','LiftVal111']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('111')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111')):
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
    if n.endswith('111') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('111'):
            names += ['Stage111.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 4096

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    u≠v ∧
    ((∃ k : ℕ, 31≤k ∧ u*k<v ∧ (v-u*k)*(x+1)^2=k*(v-u) ∧ (x+1)^3=(y+1)*k) ∨
     (∃ p a z : ℕ, p.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization p=2*a ∧
      x+1=p^a*z ∧ ¬p∣z ∧ u*z^2+(v-u)/p^(2*a) ≡ (u-v)/p^(2*a) [MOD p])) :=
  global111 hx hxy hs hu hv hc he

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hsize : v≤31*u ∨ ¬y+1∣(x+1)^3) :
    ∃ p a z : ℕ, p.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization p=2*a ∧
      x+1=p^a*z ∧ ¬p∣z ∧
      u*z^2+(v-u)/p^(2*a) ≡ (u-v)/p^(2*a) [MOD p] :=
  local111 hx hxy hs hu hv hc he hsize

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : y+1∣(x+1)^3) :
    ∃ k : ℕ, (x+1)^3=(y+1)*k ∧ 31≤k ∧
      ∀ p : ℕ, p.Prime → p∣x*(x+2) → p∣k-1 :=
  smallCenter111 hx hxy hs hd

example {x y u v p : ℕ} (hx : 0<x) (hu : 0<u) (hv : 0<v)
    (hxy : x<y) (hne : u≠v) (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    (hr : rise106 x y 1 p 3) :
    (u-v+(v-u)).factorization p=2*(x+1).factorization p :=
  even111 hx hu hv hxy hne hc he hr

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hsize : v≤31*u ∨ ¬y+1∣(x+1)^3) :
    ∃ p : ℕ, rise106 x y 1 p 3 ∧ 0<(x+1).factorization p ∧
      (u-v+(v-u)).factorization p=2*(x+1).factorization p :=
  obstruction111 hx hxy hs hu hv hc he hsize

example {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) :
    u≠v ∧ ∃ c r : ℕ, 0<c ∧ 0<r ∧ c∣v*(u-v+(v-u))^2 ∧
      u*(x+1)^2+v=c*r^3+u :=
  cube111 hx hxy hs hu hv he

example (hbeg : heightInput111) {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) :
    Nat.log 2 (x+1) ≤ 2*12^3024*(max (max u v) (v*(u-v+(v-u))^2))^576 :=
  effective111 hbeg hx hxy hs hu hv he

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let B := (y+1)/(x+1)
    let G := B.gcd K
    2≤K ∧ 0<J ∧ J≤2*K ∧ (x+1)^2<B ∧
      ∃ c R b : ℕ, 0<c ∧ c≤2*K ∧ 1<R ∧ R^2≤K ∧ 4≤b ∧
        B=G*R^b ∧ J*(x+1)^2=c*R^b+K :=
  model111 hx hxy hs hd ht hred hn

example (hbeg : exponentInput111) {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let B := (y+1)/(x+1)
    let L := 40^80*(2*K)^22
    (x+1)^4<B^2 ∧ B^2≤K^(L+2) ∧
      ∃ R b : ℕ, 1<R ∧ R^2≤K ∧ 4≤b ∧ b≤L ∧ B=B.gcd K*R^b :=
  rankHeight111 hbeg hx hxy hs hd ht hred hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let X := x+1
    let B := (y+1)/X
    let N := B/(B.gcd K)
    let H := X.gcd N
    ∃ R a b : ℕ, 1<R ∧ 0<a ∧ 3*a<b ∧ H=R^a ∧ N=R^b ∧
      H^2∣K ∧ (3∣N → ∀ p : ℕ, p.Prime → p∣N → p=3) ∧
      ∀ p : ℕ, p.Prime → p∣N → K.factorization p=2*X.factorization p ∧
        6*X.factorization p<(y+1).factorization p :=
  power111 hx hxy hs hd ht hred hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let B := (y+1)/(x+1)
    let N := B/(B.gcd K)
    ∃ q : ℕ, q.Prime ∧ q∣N ∧ 3*(x+1).factorization q<N.factorization q ∧
      (∀ p : ℕ, p.Prime → p∣N →
        p∣x+1 ∧ K.factorization p=2*(x+1).factorization p ∧ (p=3 ↔ q=3) ∧
        N.factorization p*(x+1).factorization q=N.factorization q*(x+1).factorization p) :=
  ratio111 hx hxy hs hd ht hred hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hnk : ¬K∣(x+1)^2) :
    let B := (y+1)/(x+1)
    (∀ p : ℕ, p.Prime → p∣K →
      min (B.factorization p) (K.factorization p)=2*(x+1).factorization p) ∧
    ((K.factorization 3 < B.factorization 3 ∧ ∀ p : ℕ, p.Prime → p∣K → p≠3 →
      B.factorization p < K.factorization p) ∨
     (B.factorization 3 < K.factorization 3 ∧ ∀ p : ℕ, p.Prime → p∣K → p≠3 →
      K.factorization p < B.factorization p)) :=
  signs111 hx hxy hs hd ht hred hn hnk

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let G := (x+1).gcd (M-1)
    ∃ U V : ℕ, 1<U ∧ 1<V ∧ M=U*V ∧ G∣U-1 ∧ G∣V-1 ∧ 2*G^2+1<M :=
  splitThree111 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ¬K∣(x+1)^2 :=
  cross111 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let B := (y+1)/(x+1)
    let W := (x+1).gcd (K^(x+1))
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    W=(x+1).gcd K ∧ B.gcd K=W^2 ∧ W<3*Nat.log 2 M*L ∧ ¬K∣W^2 :=
  shared111 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ((x+1).gcd K)^3<3*K :=
  cubicThree111 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ¬K∣((x+1).gcd K)^3 :=
  strictThree111 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    {p : ℕ} (hp : p.Prime) (hpk : p∣K)
    (hlo : ((y+1)/(x+1)).factorization p<K.factorization p) :
    3*(x+1).factorization p<K.factorization p :=
  sharpThree111 hx hxy hs hd ht hred h3 h9 hn hp hpk hlo

example {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) :
    ∃ q a b p : ℕ, 1<q ∧ 0<a ∧ a<b ∧ K=q^a ∧ (y+1)/(x+1)=q^b ∧
      p.Prime ∧ p≠2 ∧ p∣T+1 ∧ 20*p≤T+1 ∧
      1<b.gcd (p-1) ∧ p∣q^(b.gcd (p-1))-1 ∧ 40*b.minFac<T+1 ∧
      (b.Prime → b∣p-1 ∧ 40*b<T+1) ∧
      ∀ l r : ℕ, fixedOdd111 (T+1) x ≤ q^l → fixedOdd111 (T+1) (x+2) ≤ q^r →
        (b-(2*a+4*l)) * (b-(2*a+4*r)) ≤ 128*(T+1) :=
  mainBudgetOdd111 hx hxy hs hd ht hT ho hc

example {t B w z : ℕ} (ht : ¬3∣t) (ht2 : 2≤t) (hz : ¬3∣z)
    (he : 2*B+t=t*(3^w*z)^2+2) (hb : 3^(2*w+1)∣B) (k : ℕ) :
    ∃ Y r : ℕ, Y<3^(w+(k+1)) ∧ t*Y^2+2 ≡ t [MOD 3^(2*w+(k+1))] ∧
      3^w*z+Y=3^w*r ∧ ¬3∣r :=
  automaticVal111 ht ht2 hz he hb k

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    ∃ q a : ℕ, 1<q ∧ q∣M ∧ 0<a ∧ a≤L ∧ y/x=q^a ∧
      ∀ w z k Y r : ℕ, 0<w → x+1=3^w*z → ¬3∣z → L<3^k →
      t*Y^2+2 ≡ t [MOD 3^(2*w+k)] → x+1+Y=3^w*r → ¬3∣r →
      (3^(2*w+k)∣(y+1)/(x+1) ↔
        ∀ j : ℕ, j≤L → (2*q^j ≡ t+t*Y [MOD 3^(w+k)] ↔ j=a)) :=
  sieveVal111 hx hxy hs hd ht hred h3 h9 hn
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
    print(f'PASS. {sum(n.endswith("111") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 111 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
