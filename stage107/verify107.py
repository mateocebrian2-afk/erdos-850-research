#!/usr/bin/env python3
"""Build a closed graph of Stage 90–107 source files and audit Stage 107.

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
roots = ['Main107']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('107')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107')):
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
    if n.endswith('107') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('107'):
            names += ['Stage107.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    {q : ℕ} (hq : rise106 x y 1 q 6) (hq3 : q≠3)
    {p : ℕ} (hp : p.Prime) (hpd : p∣K) (hp3 : p≠3) :
    K.factorization p=2*(x+1).factorization p ∧ rise106 x y 1 p 6 :=
  threshold107 hx hxy hs hd ht hred hn hq hq3 hp hpd hp3

example {x y t K J p q i j k l m n r s u v w z : ℕ}
    (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hp : p.Prime) (hq : q.Prime) (hpk : p∣K) (hqk : q∣K) (hp3 : p≠3) (hq3 : q≠3)
    (hdet : ((y+1)/(x+1)).factorization p*K.factorization q ≠
      ((y+1)/(x+1)).factorization q*K.factorization p)
    (h : (y/x)^i*((y+2)/(x+2))^j*(t+1)^k*((y+1)/(x+1))^l*K^m*J^n =
      (y/x)^r*((y+2)/(x+2))^s*(t+1)^u*((y+1)/(x+1))^v*K^w*J^z) :
    i=r ∧ j=s ∧ k=u ∧ l=v ∧ m=w ∧ n=z :=
  minorSymbol107 hx hxy hs hd ht hred hp hq hpk hqk hp3 hq3 hdet h

example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1) :
    ∃ t J K : ℕ, 2*(y-x)=t*block95 x ∧ 2<t ∧ reduced107 t J K ∧
      1<J ∧ J∣t ∧ K.Coprime J ∧
      (∃ p r l : ℕ, p.Prime ∧ r.Prime ∧ l.Prime ∧ p≠r ∧ l≠p ∧ l≠r ∧
        p∣y/x ∧ r∣(y+2)/(x+2) ∧ p*r*l∣t+1) ∧
      (∃ q : ℕ, q.Prime ∧ q∣K ∧ ¬q∣t+1) ∧
      (2∣t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣(y+1)/(x+1) ∧ p*q∣K) ∧
      ∀ i j k m n r s u w z : ℕ,
        (y/x)^i*((y+2)/(x+2))^j*(t+1)^k*K^m*J^n =
        (y/x)^r*((y+2)/(x+2))^s*(t+1)^u*K^w*J^z →
        i=r ∧ j=s ∧ k=u ∧ m=w ∧ n=z :=
  main107 hx hxy hs hd

example {x y t J K i j k m n r s u w z : ℕ}
    (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h : (y/x)^i*((y+2)/(x+2))^j*(t+1)^k*K^m*J^n =
      (y/x)^r*((y+2)/(x+2))^s*(t+1)^u*K^w*J^z) :
    i=r ∧ j=s ∧ k=u ∧ m=w ∧ n=z :=
  five107 hx hxy hs hd ht hred h

example {x y t K i j k l n r s u v z : ℕ}
    (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (hT : t=2*(K+1)) (hk : 0<K)
    (h : (y/x)^i*((y+2)/(x+2))^j*(if 3∣(y+1)/(x+1) then K else t+1)^k*
      ((y+1)/(x+1))^l*(K+1)^n =
      (y/x)^r*((y+2)/(x+2))^s*(if 3∣(y+1)/(x+1) then K else t+1)^u*
      ((y+1)/(x+1))^v*(K+1)^z) :
    i=r ∧ j=s ∧ k=u ∧ l=v ∧ n=z :=
  fiveSymbol107 hx hxy hs hm ht hT hk h

example {x y t K i j k l m n r s u v w z : ℕ}
    (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (hT : t=2*(K+1)) (hk : 0<K) (h3 : ¬3∣t+1)
    (h : (y/x)^i*((y+2)/(x+2))^j*(t+1)^k*((y+1)/(x+1))^l*K^m*(K+1)^n =
      (y/x)^r*((y+2)/(x+2))^s*(t+1)^u*((y+1)/(x+1))^v*K^w*(K+1)^z) :
    i=r ∧ j=s ∧ k=u ∧ l=v ∧ m=w ∧ n=z :=
  joinSymbol107 hx hxy hs hm ht hT hk h3 h

example {x y t K B i j r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ht : 2*(y-x)=t*block95 x)
    (hT : t=2*(K+1)) (hB : y+1=(x+1)*B)
    (hk : 1<K) (hkb : K<B) (h : B^i*K^j=B^r*K^s) : i=r ∧ j=s :=
  centerRankSymbol107 hx hxy hs ht hT hB hk hkb h

example {x y t i j k r s u : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x)
    (h : (y/x)^i*((y+2)/(x+2))^j*(t+1)^k=(y/x)^r*((y+2)/(x+2))^s*(t+1)^u) :
    i=r ∧ j=s ∧ k=u :=
  rankSymbol107 hx hxy hs hm ht h

example {x y t m n k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (hk : 0<k) :
    (y/x)^m*((y+2)/(x+2))^n ≠ (t+1)^k :=
  independentSymbol107 hx hxy hs hm ht hk

example {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (he : 2*(y-x)=t*block95 x) :
    ∃ p r l : ℕ, p.Prime ∧ r.Prime ∧ l.Prime ∧ p≠r ∧ l≠p ∧ l≠r ∧
      p∣y/x ∧ r∣(y+2)/(x+2) ∧ p*r*l∣t+1 :=
  thirdStepFixed107 hx hxy hs hd he

example {x y t p r u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (he : 2*(y-x)=t*block95 x)
    (hp : p.Prime) (hr : r.Prime) (ha : y=x*p^u) (hb : y+2=(x+2)*r^v) :
    ∃ l : ℕ, l.Prime ∧ l∣t+1 ∧ ¬l∣x*(x+2) :=
  externalFixed107 hx hxy hs he hp hr ha hb

example {x t p r a b u v : ℕ} (hx : 6≤x) (ht : 0<t)
    (hp : 1<p) (hr : 1<r) (hne : p.Coprime r)
    (hl : 2*p^u=2+t*(x+1)*(x+2)) (hj : 2*r^v=2+t*x*(x+1))
    (ha : 0<a) (hb : 0<b) (he : t+1=p^a*r^b) : False :=
  compositeFixed107 hx ht hp hr hne hl hj ha hb he

example {x t a c h : ℕ} (hx : 6≤x) (ht : 0<t)
    (he : 3≤h) (ha : 2*a^h=2+t*(x+1)*(x+2)) (hc : 2*c^h=2+t*x*(x+1)) :
    (x-1)*x*(x+2)*(x+3)<t :=
  quarticFixed107 hx ht he ha hc

example {x t a c h : ℕ} (hx : 6≤x) (ht : 0<t)
    (he : 3≤h) (ha : 2*a^h=2+t*(x+1)*(x+2)) (hc : 2*c^h=2+t*x*(x+1)) :
    ¬ t+1∣a^h*c^h :=
  obstructionFixed107 hx ht he ha hc

example {w N z : ℕ} (hw : 0<w) (hn : w<N) (hd : w∣N)
    (he : N^2+1=(w^2+1)*z^2) :
    ∃ p : ℕ, p.Prime ∧ p∣N ∧ ¬p∣w :=
  minusPell107 hw hn hd he

example {q a b X : ℕ} (hq : 1<q) (ha : 0<a) (hb : 0<b)
    (he : q^b+q^a=(q^a+1)*X^2) : X^2=q^a :=
  sameBaseStep107 hq ha hb he

example {x y t q a b : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ht : 2*(y-x)=t*block95 x)
    (hq : 1<q) (ha : 0<a) (hb : 0<b)
    (he : t=2*(q^a+1)) (hB : y+1=(x+1)*q^b) : False :=
  dependentCenter107 hx hxy hs ht hq ha hb he hB

example {x y t K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (hT : t=2*(K+1)) (hk : 0<K) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣(y+1)/(x+1) ∧ p*q∣K :=
  multipleCenter107 hx hxy hs hm ht hT hk

example {x y B K s q : ℕ} (hB : 0<B) (hb : y+1=(x+1)*B)
    (he : s*B+K=(K+s)*(x+1)^2) (hq : rise106 x y 1 q 6) (hs : ¬q∣s) :
    let a := (x+1).factorization q
    ∃ Z M V : ℕ, 0<a ∧ x+1=q^a*Z ∧ K=q^(2*a)*M ∧ B=q^(5*a+1)*V ∧
      ¬q∣Z ∧ ¬q∣M ∧ s*q^(3*a+1)*V+M=(K+s)*Z^2 :=
  liftCenter107 hB hb he hq hs

example {x y t q p n : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (ht' : ¬2∣t)
    (hq : rise106 x y 1 q 6) (hp : p.Prime) (hn' : 0<n) (hn : t=p^n+2) :
    q=p ∧ n=2*(x+1).factorization p ∧ (p%8=1 ∨ p%8=7) ∧
      ∃ b : ℕ, 5*(x+1).factorization p<b ∧ y+1=(x+1)*p^b :=
  oddCenter107 hx hxy hs hm ht ht' hq hp hn' hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K) :
    1<J ∧ J∣t ∧ K.Coprime J ∧ ∃ p : ℕ, p.Prime ∧ p∣K ∧ ¬p∣t+1 :=
  privatePrime107 hx hxy hs hd ht hred

example {x y T : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ht : 2*(y-x)=T*block95 x) :
    ∃ L r : ℕ, 0<L ∧ 0<r ∧ r.Coprime L ∧ L∣block95 x ∧
      L*(T+3*(x+1)^2-2)=r*block95 x ∧ 4*r≠15*L ∧
      (∀ i d : ℕ, i≤2 → d∣x+i → d.Coprime 2 →
        (d∣part95 (y+i) (x+i) 2 ↔ (d:ℤ)∣coefficientHermite107 i L r)) ∧
      ∀ i p : ℕ, i≤2 → p.Prime → 4*(x+i).factorization p < (y+i).factorization p →
        let k := (x+i).factorization p
        (p:ℤ)^k∣coefficientHermite107 i L r ∧
        (p:ℤ)^(2*k)∣coefficientHermite107 i L r + (x+i:ℕ)*slopeHermite107 i L r :=
  liftsHermite107 hx hxy hs ht

example {x y : ℕ} (hx : 0<x)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h0 : x^2∣y) (hc : (x+1)^2∣y+1) (h2 : (x+2)^2∣y+2) :
    8∣x+1 ∧ (x+2)^6<y+1 ∧
    ∃ r : ℕ, 2∣r ∧ 6≤r ∧
      2*(y+1)+3*(x+1)^5=r*(block95 x)^2+5*(x+1)^3 ∧
      (∀ p : ℕ, p.Prime → p∣(y/x^2) → (p:ℤ)∣4*(r:ℤ)-15) ∧
      (∀ p : ℕ, p.Prime → p∣((y+1)/(x+1)^2) → p∣r) ∧
      (∀ p : ℕ, p.Prime → p∣((y+2)/(x+2)^2) → p∣4*r+15) :=
  squareHermite107 hx hs h0 hc h2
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
    print(f'PASS. {sum(n.endswith("107") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 107 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
