#!/usr/bin/env python3
"""Build a closed graph of Stage 90–109 source files and audit Stage 109.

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
roots = ['Pair109','Fixed109','MainFree109','FixedOdd109']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('109')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109')):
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
    if n.endswith('109') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('109'):
            names += ['Stage109.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109']
    a += ['#print axioms '+n for n in names]
    a.append('''
example {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    let P := block95 x
    let N := 2*(y-x)
    let D := missing109 P N
    let t := N / P.gcd N
    let R := missing109 ((x+1)^2) (2*D*(y+1))
    let U := missing109 (t+D) (x*(x+2))
    x+1<max (9*D^2*R^3*U) (6*D*R^3*U^2) :=
  universal109 hx hxy hs

example {x y t D R U : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (ht : 2*D*(y-x)=t*block95 x) (hD : 0<D) (hR : 0<R) (hU : 0<U)
    (hc : (x+1)^2∣R*(2*D*(y+1))) (he : t+D∣U*(x*(x+2))) :
    x+1<max (9*D^2*R^3*U) (6*D*R^3*U^2) :=
  rational109 hx hxy hs ht hD hR hU hc he

example {x y t R U : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (ht : 2*(y-x)=t*block95 x) (hR : 0<R) (hU : 0<U)
    (hc : (x+1)^2∣R*(2*(y+1))) (he : t+1∣U*(x*(x+2))) :
    x+1<9*R^3*U^2 :=
  pair109 hx hxy hs ht hR hU hc he

example {x y t R U : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x) (hR : 0<R) (hU : 0<U)
    (hc : (x+1)^2∣R*(2*(y+1))) (he : t+1∣U*(x*(x+2))) (hb : 9*R^3*U^2≤x+1) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  newPrimePair109 hx hxy hm ht hR hU hc he hb

example {D R Z U d H : ℕ} (hD : 0<D) (hr : 0<R) (hz : 0<Z) (hu : 0<U) (hd : 0<d)
    (hh : H+1=(R*Z)^2) (he : d*Z+3*D∣U*H) (hb : 9*D^2*R^2*U≤Z) (hc : 6*D*R^2*U^2≤Z) : d=3*D*R :=
  scaled109 hD hr hz hu hd hh he hb hc

example {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (he : t=3*(x+1)+2) : False :=
  exclude109 hx hxy hs hd ht he

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K ∧ (y+1).factorization p=(x+1).factorization p :=
  fixed109 hx hxy hs hd ht hred hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hk : ∀ p : ℕ, p.Prime → p∣x+1 → p∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  newPrime109 hx hxy hm ht hred hk hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K) (h9 : ¬9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) : 2∣t :=
  singleEven109 hx hxy hs hd ht hred hX hk3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K) (h9 : ¬9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K :=
  singleEscape109 hx hxy hs hd ht hred hX hk3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K ∧ p≠3 ∧
      (y+1).factorization p=(x+1).factorization p :=
  unchangedThree109 hx hxy hs hd ht hred h3 h9 hn

example {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hk : ∀ p : ℕ, p.Prime → p∣x+1 → p∣K) :
    let M := (t+1)/3
    10≤M ∧ M<3538 ∧ M%3=1 ∧ x+1<102000000 ∧
    (∀ p : ℕ, p.Prime → p∣x+1 → p∣M-1) ∧
    3*(x*(x+2)) ≡ 12*M+40*M^2 [MOD M^3] ∧
    ∃ a c : ℕ, 0<a ∧ 0<c ∧ a<120 ∧ c<120 ∧ x+1∣(M-1)*(2*(a*c)) :=
  finiteThree109 hx hxy hs hd ht hred h3 h9 hn hk

example {x y t D : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hc : (x+1)^2∣2*(y+1))
    (hD : 0<D) (hdiv : t+1∣D*((y/x)*((y+2)/(x+2))))
    (hsmall : D=1 ∨ (9*D^2≤x+1 ∧ (3∣x+1 ∨ ¬3∣t+1)) ∨
      ∃ Q : ℕ, 3*D≤Q ∧ Q∣x+1 ∧ Q*(x+1)^2∣2*(y+1)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x :=
  newPrimeFree109 hx hxy ht hc hD hdiv hsmall

example {x y t D Q : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hD : 0<D) (hdiv : t+1∣D*((y/x)*((y+2)/(x+2))))
    (hq : 2≤Q) (hqx : Q∣x+1) (hcy : (x+1)^2∣2*(y+1))
    (hqy : Q*(x+1)^2∣2*(y+1) ∨ ∃ q : ℕ, rise106 x y 1 q 6 ∧ Q=q^((x+1).factorization q)) :
    1<D ∧ Q<3*D ∧ ((3∣x+1 ∨ ¬3∣t+1) →
      x+1<9*D^2 ∨ (t=3*(x+1)+2 ∧ Q=3 ∧ 3∣x+1)) :=
  costFree109 hx hxy hs hd ht hD hdiv hq hqx hcy hqy

example {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) :
    (∃ i p : ℕ, (i=0 ∨ i=2) ∧ p.Prime ∧ p≠2 ∧ p∣x+i ∧
      ¬p∣T+1 ∧ (y+i).factorization p=(x+i).factorization p) ∨
    (∃ q a b u : ℕ, 1<q ∧ 0<a ∧ a<b ∧ K=q^a ∧ (y+1)/(x+1)=q^b ∧
      Odd b ∧ (q%5=2 ∨ q%5=3) ∧ q=3*2^u+1 ∧ 3∣x+1 ∧
      (K%5=1 ∨ K%5=4) ∧ 9∣2*q^b+K ∧
      ∀ p : ℕ, p.Prime → p≠2 → localOdd109 q K (q^b) p) :=
  fixedEndpointOdd109 hx hxy hs hd ht hT ho hc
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
    print(f'PASS. {sum(n.endswith("109") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 109 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
