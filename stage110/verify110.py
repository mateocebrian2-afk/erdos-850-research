#!/usr/bin/env python3
"""Build a closed graph of Stage 90–110 source files and audit Stage 110.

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
roots = ['Half110','Triple110','PairEnd110','MainOdd110']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('110')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110')):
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
    if n.endswith('110') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('110'):
            names += ['Stage110.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hr : ¬3∣x+1 ∨ ¬9∣K ∨ 2^96≤x+1) :
    let X := x+1
    let W := X.gcd (K^X)
    let F := X/W
    W^2<X ∧ X<F^2 ∧ W*F=X ∧ F.Coprime K ∧
      ∀ p : ℕ, p.Prime → p∣F → (y+1).factorization p=X.factorization p :=
  half110 hx hxy hs hd ht hred hn hr

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hr : ¬3∣x+1 ∨ ¬9∣K ∨ 2^96≤x+1) (hw : x+1≤((x+1).gcd (K^(x+1)))^2) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  outside110 hx hxy hm ht hred hn hr hw

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p∣x ∧ q∣x+1 ∧ r∣x+2 ∧ ¬p∣t+1 ∧ ¬q∣K ∧ ¬r∣t+1 ∧
      (p*q*r).Coprime ((y/x)*((y+1)/(x+1))*((y+2)/(x+2))) :=
  triple110 hx hxy hs hd ht hred hX hk3 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    1<rest110 x (t+1) ∧ 1<rest110 (x+2) (t+1) ∧
    (rest110 x (t+1)).Coprime (t+1) ∧ (rest110 (x+2) (t+1)).Coprime (t+1) :=
  outer110 hx hxy hs hd ht hred hX hk3 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ b N : ℕ, t+1=3^b*N ∧ 2*N<x :=
  height110 hx hxy hs hd ht hred hX hk3 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ f M m n d : ℕ, ¬3∣M ∧ t+1=3^f*M ∧ 0<d ∧
      (y/x)^m*((y+2)/(x+2))^n=M^d :=
  relation110 hx hxy hs hd ht hred hX hk3 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) (h3 : ¬3∣x+1 ∨ ¬3∣K) :
    let W := (x+1).gcd (K^(x+1))
    1<W ∧ K=3^(K.factorization 3)*W^2 ∧ W^4∣(y+1)/(x+1) :=
  away110 hx hxy hs hd ht hred hn h3

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) (h3 : ¬3∣x+1 ∨ ¬3∣K) :
    ((x+1).gcd (K^(x+1)))^2<x+1 :=
  compare110 hx hxy hs hd ht hred hn h3

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) (h9 : ¬9∣K) :
    ((x+1).gcd (K^(x+1)))^2<x+1 :=
  single110 hx hxy hs hd ht hred hX hk3 hn h9

example {q a n : ℕ} (hq : 11≤q) (hq3 : ¬3∣q) (ha : 2≤a)
    (han : a≤n) (hd : 3*q^a+1∣q^n+1) : 6*a≤n :=
  order110 hq hq3 ha han hd

example {q a n : ℕ} (hq : 11≤q) (ha : 2≤a) (hn : 6*a≤n) :
    2*(3*q^a*((q+1)*n))^2<q^n :=
  growth110 hq ha hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    (∀ W : ℕ, W∣x+1 → (∀ p : ℕ, p.Prime → p∣W → p∣K) → W≤2*(M-1)*L^2) ∧
    (∀ G : ℕ, G∣x+1 → (∀ p : ℕ, p.Prime → p∣G →
      2*(x+1).factorization p≤((y+1)/(x+1)).factorization p) →
      G<3*Nat.log 2 M*L) :=
  sizeThree110 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let X := x+1
    let M := (t+1)/3
    let L := Nat.log 2 (8*X^3)
    let W := X.gcd (K^X)
    let F := X/W
    1<F ∧ W*F=X ∧ F.Coprime K ∧
    (∀ p : ℕ, p.Prime → p∣F → (y+1).factorization p=X.factorization p) ∧
    W≤2*(M-1)*L^2 ∧ X≤2*(M-1)*L^2*F ∧
    (224532838≤M → X^4<81*(2*F*L^2)^5) :=
  massThree110 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    {q : ℕ} (hq : rise106 x y 1 q 6) (hq3 : q≠3) :
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    ∃ G : ℕ, G∣x+1 ∧ 1<G ∧ G<3*Nat.log 2 M*L ∧
      K=3^(K.factorization 3)*G^2 ∧
      (∀ p : ℕ, p.Prime → p∣G → rise106 x y 1 p 6) :=
  thinThree110 hx hxy hs hd ht hred h3 h9 hn hq hq3

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hlarge : 2^96≤x+1) :
    let X := x+1
    let F := X / X.gcd (K^X)
    X<F^2 ∧ F.Coprime K ∧
    ∀ p : ℕ, p.Prime → p∣F → (y+1).factorization p=X.factorization p :=
  halfThree110 hx hxy hs hd ht hred h3 h9 hn hlarge

example {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) :
    ∃ i p : ℕ, (i=0 ∨ i=2) ∧ p.Prime ∧ p≠2 ∧ p∣x+i ∧
      ¬p∣T+1 ∧ (y+i).factorization p=(x+i).factorization p :=
  fixedEndpointOdd110 hx hxy hs hd ht hT ho hc

example {x y t J K W N : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (he : 2∣t) (hK : K=W^2) (hB : (y+1)/(x+1)=N^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p*q∣W / W.gcd (x+1) :=
  pairEnd110 hx hxy hs hd ht hred he hK hB

example {x y t J K W N : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (he : 2∣t) (hK : K=W^2) (hB : (y+1)/(x+1)=N^2)
    {q : ℕ} (hq : rise106 x y 1 q 6) (hq3 : q≠3) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J :=
  rankEnd110 hx hxy hs hd ht hred he hK hB hq hq3

example {x y t J K W N : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (he : 2∣t) (hK : K=W^2) (hB : (y+1)/(x+1)=N^2)
    (h3 : ¬3∣x+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J :=
  outsideThreeEnd110 hx hxy hs hd ht hred he hK hB h3

example {x y t J K W N : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (he : 2∣t) (hK : K=W^2) (hB : (y+1)/(x+1)=N^2) :
    ∃ p : ℕ, p.Prime ∧ p≠3 ∧ p∣K ∧ 2*(x+1).factorization p<K.factorization p :=
  obstructionEnd110 hx hxy hs hd ht hred he hK hB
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
    print(f'PASS. {sum(n.endswith("110") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 110 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
