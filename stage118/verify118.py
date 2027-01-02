#!/usr/bin/env python3
"""Build a closed graph of Stage 90–118 source files and audit Stage 118.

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
roots = ['Skolem118']
src, deps = {}, {}


def visit(name):
    if name in src or (args.prebuilt and not name.endswith('118')):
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
        if not mod.endswith(('90','91','92','93','94','95','96','97','98','99','100','101','102','103','104','105','106','107','108','109','110','111','112','113','114','115','116','117','118')):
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
    if n.endswith('118') and 'warning:' in output:
        raise RuntimeError(n+' emitted a warning\n'+output)
    return n


def audit():
    names = []
    for n in sorted(src):
        if n.endswith('118'):
            names += ['Stage118.'+t for t in re.findall(
                r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([\w']+)", src[n].read_text(), re.M)]
    a = ['import '+n for n in roots]+['open Stage95 Stage96 Stage97 Stage98 Stage99 Stage103 Stage104 Stage105 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118 Filter']
    a += ['#print axioms '+n for n in names]
    a.append('''
set_option exponentiation.threshold 5888
set_option maxHeartbeats 2300000

example (l : Ultrafilter ℕ) (a : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, compatibleProfile118 r ∧
      ∀ M : ℕ, 0<M → ∀ᶠ n in (l : Filter ℕ), a n ≡ r M [MOD M] :=
  coherentProfile118 l a

example {u v i c d M N k h z r : ℕ} {S : Finset ℕ}
    (hmn : M∣N) (hk : k≤h) (hw : rowProfile118 u v i S c d N h z r) :
    rowProfile118 u v i S c d M k z r :=
  downProfile118 hmn hk hw

example {u v M z : ℕ} {a : Fin 3 → ℕ}
    (h : ∀ i : Fin 3, a i ≡ poly112 z u v i.val [MOD M]) :
    curveProfile118 u v M a :=
  forwardProfile118 h

example {u v M z : ℕ} {a : Fin 3 → ℕ} (hu : 0<u)
    (h : curveProfile118 u v (4*u*M) a) (hd : 2*u*(z+1)+a 2 ≡ a 0 [MOD 4*u*M])
    (i : Fin 3) : a i ≡ poly112 z u v i.val [MOD M] :=
  inverseProfile118 hu h hd i

example {p M i j : ℕ} (hp : p.Prime) (hm : 0<M)
    (hi : M ≤ i) (hj : M ≤ j) (he : i ≡ j [MOD M.totient]) :
    p^i ≡ p^j [MOD M] :=
  powerProfile118 hp hm hi hj he

example {S : Finset ℕ} {n M : ℕ} {e : ℕ → ℕ}
    (hm : 0<M) (hn : 0<n) (hs : n.primeFactors=S) (hd : ∀ p ∈ S, p^M∣n)
    (he : ∀ p ∈ S, n.factorization p ≡ e p [MOD M.totient]) :
    evalProfile118 S M e ≡ n [MOD M] :=
  productProfile118 hm hn hs hd he

example {u v : ℕ} {f : triple116 u v}
    (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) :
    ∃ S : Fin 3 → Finset ℕ, ∃ c d : Fin 3 → ℕ,
      apartProfile118 S d ∧ jointProfile118 f S c d :=
  fixedProfile118 hv hP hf H

example {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    (h : jointProfile118 f S c d) (M : ℕ) (hm : 0<M) (hd : pool114 u v∣M) :
    rooted116 u v f M :=
  returnProfile118 h M hm hd

example {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    (hP : 0<pool114 u v) (h : jointProfile118 f S c d)
    (M k : ℕ) (hm : 0<M) :
    ∃ z : ℕ, ∃ n : Fin 3 → ℕ, ∀ i : Fin 3,
      0<n i ∧ (n i).primeFactors=S i ∧ (∀ p ∈ S i, p^k∣n i) ∧
      c i*d i*n i ≡ poly112 z u v i.val [MOD M] :=
  exteriorProfile118 hP h M k hm

example {x z u v M i : ℕ} (h : x ≡ z [MOD M]) :
    poly112 x u v i ≡ poly112 z u v i [MOD M] :=
  polyProfile118 (u:=u) (v:=v) (i:=i) h

example {u v : ℕ}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ} {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ}
    (hP : 0<pool114 u v) (h : periodicData118 (u:=u) (v:=v) S c d X E)
    (M : ℕ) (hm : 0<M) (i : Fin 3) :
    valueProfile118 S c d E M i ≡ poly112 (X M) u v i.val [MOD M] :=
  imageProfile118 hP h M hm i

example {u v : ℕ}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ} {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ}
    (hv : 0<v) (h : periodicData118 (u:=u) (v:=v) S c d X E)
    (M : ℕ) (hm : 0<M) (hd : pool114 u v∣M) :
    layer114 u v M (X (v*M)) ∧ ∀ i : Fin 3, (poly112 (X (v*M)) u v i.val).gcd v=c i :=
  startProfile118 hv h M hm hd

example {u v : ℕ} {f : triple116 u v}
    (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) :
    ∃ S : Fin 3 → Finset ℕ, ∃ c d : Fin 3 → ℕ, jointProfile118 f S c d :=
  jointSelectProfile118 hv hP hf H

example {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    (hP : 0<pool114 u v) (h : jointProfile118 f S c d) : apartProfile118 S d :=
  apartSelectProfile118 hP h

example {u v M z a b : ℕ}
    (h0 : a ≡ poly112 z u v 0 [MOD M]) (h2 : b ≡ poly112 z u v 2 [MOD M]) :
    2*u*(z+1)+b ≡ a [MOD M] :=
  differenceProfile118 h0 h2

example {d a b N : ℕ} (hm : 0<N) (hd : d∣N)
    (h : a ≡ b [MOD d]) : ∃ z : ℕ, d*z+b ≡ a [MOD N] :=
  preimageProfile118 hm hd h

example {u v M N z a b : ℕ} (hu : 0<u)
    (hn : 0<N) (hd : 2*u*M∣N)
    (ha : a ≡ poly112 z u v 0 [MOD 2*u*M]) (hb : b ≡ poly112 z u v 2 [MOD 2*u*M]) :
    ∃ w : ℕ, w ≡ z [MOD M] ∧ 2*u*(w+1)+b ≡ a [MOD N] :=
  linearProfile118 hu hn hd ha hb

example {a b M : ℕ} (h : ∀ p k : ℕ, p.Prime → p^k∣M →
    a ≡ b [MOD p^k]) : a ≡ b [MOD M] :=
  localProfile118 h

example {u v M : ℕ} {a b : Fin 3 → ℕ}
    (h : ∀ i : Fin 3, a i ≡ b i [MOD M]) (he : curveProfile118 u v M b) :
    curveProfile118 u v M a :=
  curveTransferProfile118 h he

example {u v z : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ}
    (h : seedProfile118 f S c d E z)
    (he : ∀ p k : ℕ, p.Prime → curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)))
    (M : ℕ) (hm : 0<M) : curveProfile118 u v M (valueProfile118 S c d E M) :=
  localCurveProfile118 h he M hm

example {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f) :
    (∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) ↔
      ∃ (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ) (E : ℕ → Fin 3 → ℕ → ℕ) (z : ℕ),
      seedProfile118 f S c d E z ∧ ∀ p k : ℕ, p.Prime →
        curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)) :=
  mainProfile118 hu hv hP hf

example {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f) :
    (∃ M : ℕ, 0<M ∧ pool114 u v∣M ∧ ¬rooted116 u v f M) ↔
      ∀ (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ) (E : ℕ → Fin 3 → ℕ → ℕ) (z : ℕ),
      seedProfile118 f S c d E z → ∃ p k : ℕ, p.Prime ∧
        ¬curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)) :=
  obstructionProfile118 hu hv hP hf

example {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    (hP : 0<pool114 u v) (h : jointProfile118 f S c d) :
    ∃ X : ℕ → ℕ, ∃ E : ℕ → Fin 3 → ℕ → ℕ,
      periodicData118 (u:=u) (v:=v) S c d X E :=
  periodicProfile118 hP h

example {u v : ℕ} {f : triple116 u v}
    (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f) :
    (∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) ↔
      ∃ (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ) (X : ℕ → ℕ) (E : ℕ → Fin 3 → ℕ → ℕ),
      apartProfile118 S d ∧ jointProfile118 f S c d ∧
      periodicData118 (u:=u) (v:=v) S c d X E :=
  globalProfile118 hv hP hf

example {u v M z : ℕ} (hm : 0<M) (hd : pool114 u v∣M)
    (hl : layer114 u v (pool114 u v) z)
    (hs : ∀ i : Fin 3, screen114 (base114 u v i.val) M (target114 z u v i.val)) :
    layer114 u v M z :=
  rebuildProfile118 hm hd hl hs

example {l : Ultrafilter ℕ} (ht : (l : Filter ℕ) ≤ atTop)
    {u v i q : ℕ} {a z : ℕ → ℕ} (hv : 0<v) (hP : 0<pool114 u v)
    (hq : q.Prime) (hb : q∣base114 u v i)
    (ha : ∀ n : ℕ, supported114 (base114 u v i) (a n))
    (hh : ∀ n : ℕ, a n ≡ target114 (z n) u v i [MOD pool114 u v*n.factorial])
    (hf : ∀ n e : ℕ, q^e∣pool114 u v*n.factorial → q^e∣target114 (z n) u v i) :
    ∃ S : Finset ℕ, ∃ c d : ℕ, frameProfile118 u v i q S c d ∧
      ∀ M k : ℕ, 0<M → ∀ᶠ n in (l : Filter ℕ),
        ∃ r : ℕ, rowProfile118 u v i S c d M k (z n) r :=
  rowSelectProfile118 ht hv hP hq hb ha hh hf

example {u v M z w : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hm : 0<M) (hd : pool114 u v∣M)
    (h : seedProfile118 f S c d E z)
    (hw : w ≡ z [MOD v*pool114 u v])
    (ha : ∀ i : Fin 3, valueProfile118 S c d E (4*u*(v*M)) i ≡ poly112 w u v i.val [MOD v*M])
    (i : Fin 3) :
    screen114 (base114 u v i.val) M (target114 w u v i.val) ∧
      ∀ e : ℕ, (f i).val^e∣M → (f i).val^e∣target114 w u v i.val :=
  screenProfile118 hu hv hm hd h hw ha i

example {u v M z : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v)
    (hm : 0<M) (hd : pool114 u v∣M)
    (h : seedProfile118 f S c d E z)
    (he : curveProfile118 u v (4*u*(v*M)) (valueProfile118 S c d E (4*u*(v*M)))) :
    rooted116 u v f M :=
  sufficientProfile118 hu hv hP hm hd h he

example {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v)
    (h : jointProfile118 f S c d)
    (he : periodicData118 (u:=u) (v:=v) S c d X E) :
    ∃ z : ℕ, seedProfile118 f S c d E z :=
  seedSelectProfile118 hu hv hP h he

example {u v M z : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v)
    (hm : 0<M) (hd : pool114 u v∣M)
    (h : seedProfile118 f S c d E z)
    (he : curveProfile118 u v (4*u*(v*M)) (valueProfile118 S c d E (4*u*(v*M)))) :
    ∃ w : ℕ, w ≡ z [MOD v*pool114 u v] ∧ ∀ i : Fin 3,
      valueProfile118 S c d E (4*u*(v*M)) i ≡ poly112 w u v i.val [MOD v*M] :=
  realizeProfile118 hu hv hP hm hd h he

example {l : Ultrafilter ℕ} {a : ℕ → ℕ} {b : ℕ}
    (h : ∀ᶠ n in (l : Filter ℕ), a n ≤ b) :
    ∃ c : ℕ, ∀ᶠ n in (l : Filter ℕ), a n = c :=
  finiteProfile118 h

example {l : Ultrafilter ℕ} (a : ℕ → ℕ) :
    (∃ c : ℕ, ∀ᶠ n in (l : Filter ℕ), a n = c) ∨
    ∀ k : ℕ, ∀ᶠ n in (l : Filter ℕ), k ≤ a n :=
  selectProfile118 (l:=l) a

example {l : Ultrafilter ℕ} (a : ℕ → ℕ) (P : ℕ) :
    ∃ e : ℕ → ℕ, (∀ p : ℕ, risesProfile118 l a p → e p = 0) ∧
      ∀ᶠ n in (l : Filter ℕ), ∀ p ∈ P.primeFactors, ¬risesProfile118 l a p →
        (a n).factorization p = e p :=
  factProfile118 (l:=l) a P

example {l : Ultrafilter ℕ} {a : ℕ → ℕ} {B : ℕ}
    (hB : 0<B) (ha : ∀ n : ℕ, supported114 B (a n)) :
    ∃ S : Finset ℕ, ∃ d : ℕ,
      (∀ p : ℕ, p ∈ S ↔ p ∈ B.primeFactors ∧ risesProfile118 l a p) ∧
      supported114 B d ∧ (∀ p ∈ S, ¬p∣d) ∧
      ∀ᶠ n in (l : Filter ℕ), ∀ p : ℕ, p ∉ S → (a n).factorization p=d.factorization p :=
  stableProfile118 (l:=l) hB ha

example {a d k : ℕ} {S : Finset ℕ} (ha : 0<a) (hd : 0<d)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ ¬p∣d ∧ k+1≤a.factorization p)
    (he : ∀ p : ℕ, p ∉ S → a.factorization p=d.factorization p) :
    ∃ n : ℕ, 0<n ∧ d*n=a ∧ n.primeFactors=S ∧ ∀ p ∈ S, p^k∣n :=
  splitProfile118 ha hd hs he

example {l : Ultrafilter ℕ} (ht : (l : Filter ℕ) ≤ atTop)
    (P : ℕ) {M : ℕ} (hm : 0<M) : ∀ᶠ n in (l : Filter ℕ), M∣P*n.factorial :=
  precisionProfile118 ht P hm

example {M p a d t : ℕ} (hp : p.Prime)
    (ha : 0<a) (he : a.factorization p=d.factorization p)
    (hd : p^(d.factorization p+1)∣M) (ht : a ≡ t [MOD M]) :
    t.factorization p = d.factorization p :=
  transferProfile118 hp ha he hd ht

example {l : Ultrafilter ℕ} (ht : (l : Filter ℕ) ≤ atTop)
    {P d : ℕ} {S : Finset ℕ} {a t : ℕ → ℕ}
    (ha : ∀ n : ℕ, 0<a n) (hh : ∀ n : ℕ, a n ≡ t n [MOD P*n.factorial])
    (he : ∀ᶠ n in (l : Filter ℕ), ∀ p : ℕ, p ∉ S → (a n).factorization p=d.factorization p) :
    ∀ᶠ n in (l : Filter ℕ), ∀ p ∈ P.primeFactors, p ∉ S →
      (t n).factorization p = d.factorization p :=
  eventualProfile118 ht ha hh he

example {B d M : ℕ} {S : Finset ℕ}
    (hd : supported114 B d) (hs : ∀ p ∈ S, Nat.Prime p ∧ p∣B ∧ ¬p∣d) (e : ℕ → ℕ) :
    supported114 B (d*evalProfile118 S M e) :=
  supportedProfile118 (M:=M) hd hs e

example {M p e : ℕ} {S : Finset ℕ}
    (hm : 0<M) (hp : p.Prime) (hs : p ∈ S) (hd : p^e∣M) (t : ℕ → ℕ) :
    p^e∣evalProfile118 S M t :=
  divisibleProfile118 hm hp hs hd t

example {M N : ℕ} {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ} (hm : 0<M) (hn : 0<N) (hmn : M∣N)
    (he : ∀ i : Fin 3, ∀ p : ℕ, compatibleProfile118 (fun L => E L i p))
    (i : Fin 3) (hs : ∀ p ∈ S i, Nat.Prime p) :
    valueProfile118 S c d E N i ≡ valueProfile118 S c d E M i [MOD M] :=
  reduceProfile118 (c:=c) (d:=d) hm hn hmn he i hs

example (u v n : ℕ) :
    (traceRigid118 u v n)^2 - 4*((u:ℤ)*v)^n =
      ((u:ℤ)^2-4*u*v)*(coeffRigid118 u v n).1^2 :=
  normRigid118 u v n

example {n : ℕ} (u v : ℕ) (hn : 0<n) :
    (u:ℤ) ∣ traceRigid118 u v n :=
  dvdTraceRigid118 u v hn

example {v n : ℕ} (hv : 1<v) (hn : 0<n) :
    traceRigid118 1 v n ^2 < 4*(v:ℤ)^n :=
  strictRigid118 hv hn

example {u v n s t : ℕ} {k : ℤ} (hv : 0<v) (hne : u≠v)
    (hn : 0<n) (hc : u.Coprime s) (ht : 0<t) (hk : k≠0) :
    formRigid118 u v n s t k ≠ 0 :=
  neRigid118 hv hne hn hc ht hk

example {m u v n : ℕ} {a k : ZMod m} (hn : 0<n)
    (h : a^2=k*u*a-k^2*u*v) :
    (a^n)^2 - k^n*(traceRigid118 u v n : ZMod m)*a^n + (k^2*u*v)^n = 0 :=
  powRigid118 hn h

example {m u v z i j : ℕ} (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣poly112 z u v j) :
    let a : ZMod m := poly112 z u v i
    let k : ZMod m := scaleRigid118 i
    a^2=k*u*a-k^2*u*v :=
  polyRigid118 hi hj hj1 hij hd

example {m u v z i j s t n : ℕ} (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣poly112 z u v j) (hn : 0<n)
    (he : s ≡ t*(poly112 z u v i)^n [MOD m]) :
    (m:ℤ) ∣ formRigid118 u v n s t (scaleRigid118 i) :=
  divRigid118 hi hj hj1 hij hd hn he

example {u v n s t c H : ℕ} {k : ℤ} (hc : c≤v) (hs : s≤H) (ht : t≤H)
    (hk : k.natAbs≤2) :
    (formRigid118 u v n (c^n*s) t k).natAbs ≤ costRigid118 u v n * H^2 :=
  sizeRigid118 hc hs ht hk

example {u v n z i j m s t : ℕ}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hn : 0<n)
    (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣target114 z u v j) (hs : u.Coprime s) (ht : 0<t)
    (he : s ≡ t*(target114 z u v i)^n [MOD m]) :
    m ≤ costRigid118 u v n * (max s t)^2 :=
  mainRigid118 hv hc hne hn hi hj hj1 hij hd hs ht he

example {u v n z m s t : ℕ}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hn : 0<n)
    (hd : m∣poly112 z u v 0 * poly112 z u v 2) (hs : u.Coprime s) (ht : 0<t)
    (he : s ≡ t*(target114 z u v 1)^n [MOD m]) :
    m ≤ costRigid118 u v n * (max s t)^2 :=
  centerRigid118 hv hc hne hn hd hs ht he

example {u v n s : ℕ} {t k : ℤ} (hv : 0<v) (hne : u≠v)
    (hn : 0<n ∨ (u≠1 ∧ (u:ℤ)∣t)) (hc : u.Coprime s) (ht : t≠0) (hk : k≠0) :
    pairFormRigid118 u v n s t k ≠ 0 :=
  pairNeRigid118 hv hne hn hc ht hk

example {m z u v j : ℕ} (hj : j≤2) (hj1 : j≠1)
    (hd : m∣poly112 z u v j) :
    (poly112 z u v 1 : ZMod m)*poly112 z u v (2-j) = -2*u*v :=
  pairProductRigid118 hj hj1 hd

example {m z u v i j n s : ℕ} {t : ℤ}
    (hv : 0<v) (hne : u≠v)
    (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣poly112 z u v j) (hn : 0<n ∨ (u≠1 ∧ (u:ℤ)∣t))
    (hs : u.Coprime s) (ht : t≠0)
    (he : (s:ZMod m) = (t:ZMod m)*(poly112 z u v i : ZMod m)^n) :
    m ≤ s^2+2^n*(traceRigid118 u v n).natAbs*t.natAbs*s+(4*u*v)^n*t.natAbs^2 :=
  pairLimitRigid118 hv hne hi hj hj1 hij hd hn hs ht he

example {m z u v i j n e s t : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣target114 z u v j) (hn : 0<n ∨ (u≠1 ∧ 0<e))
    (hs : u.Coprime s) (ht : 0<t)
    (he : s ≡ t*(target114 z u v i)^n*
      (target114 z u v 1*target114 z u v (2-j))^e [MOD m]) :
    m ≤ pairCostRigid118 u v n e * (max s t)^2 :=
  pairBoundRigid118 hu hv hc hne hi hj hj1 hij hd hn hs ht he

example {z x u v M p : ℕ} (hv : 0<v) (hM : 0<M)
    (hd : pool114 u v∣M) (hp : 0<p) (hcp : p.Coprime M) (hl : layer114 u v M z)
    (hx : ∀ i : ℕ, i≤2 → ∃ n : ℕ, supported114 (base114 u v i) n ∧
      n ≡ target114 z u v i [MOD M] ∧ value116 z u v i n ≡ poly112 x u v i [MOD p]) :
    ∃ w : ℕ, w ≡ z [MOD v*M] ∧ w ≡ x [MOD p] ∧ layer114 u v (M*p) w :=
  attach118 hv hM hd hp hcp hl hx

example {B M t n : ℕ} (hm : 0<M) (hd : B∣M) (hn : rep118 B M t n) :
    let g := t.gcd M
    g∣n ∧ supported114 g (n/g) ∧ (n/g).Coprime (M/g) ∧ n/g ≡ t/g [MOD M/g] :=
  split118 hm hd hn

example {B M t n a : ℕ} (hn : rep118 B M t n) (ha : kernel118 M t a) :
    rep118 B M t (n*a) :=
  mult118 hn ha

example {B M t n r C : ℕ} (hm : 0<M) (hd : B∣M)
    (hC : 0<C) (hc : M.Coprime C) (hn : rep118 B M t n) :
    (∃ w, rep118 B M t w ∧ w ≡ r [MOD C]) ↔
      ∃ a, kernel118 M t a ∧ n*a ≡ r [MOD C] :=
  fiber118 (r:=r) hm hd hC hc hn

example {u v C : ℕ} (hC : 0<C) (hcu : (2*u).Coprime C) (a : ℕ → ℕ) :
    curve118 u v C a ↔ ∃ x : ℕ, ∀ i : ℕ, i≤2 → a i ≡ poly112 x u v i [MOD C] :=
  curvePoint118 (v:=v) hC hcu a

example {u v M C : ℕ} (hd : pool114 u v∣M) (hc : M.Coprime C) :
    (2*u).Coprime C :=
  coprime118 hd hc

example {u v M C z w : ℕ} {n : ℕ → ℕ}
    (hv : 0<v) (hm : 0<M) (hd : pool114 u v∣M) (hC : 0<C) (hc : M.Coprime C)
    (hn : reps118 u v M z n) (hw : w ≡ z [MOD v*M]) (hl : layer114 u v (M*C) w) :
    meets118 u v M z C n :=
  meetsOf118 hv hm hd hC hc hn hw hl

example {u v M C z : ℕ} {n : ℕ → ℕ} {f : triple116 u v}
    (hv : 0<v) (hm : 0<M) (hd : pool114 u v∣M) (hC : 0<C) (hc : M.Coprime C)
    (hf : anchors116 u v f) (hz : witnessAnchor117 f M z) (hn : reps118 u v M z n) :
    meets118 u v M z C n ↔ ∃ w, w ≡ z [MOD v*M] ∧ witnessAnchor117 f (M*C) w :=
  meetsIff118 hv hm hd hC hc hf hz hn

example {u v M C : ℕ} {f : triple116 u v}
    (hv : 0<v) (hm : 0<M) (hd : pool114 u v∣M) (hC : 0<C) (hc : M.Coprime C)
    (hf : anchors116 u v f) : rooted116 u v f (M*C) ↔ hit118 f M C :=
  exact118 hv hm hd hC hc hf

example {u v A W b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hw : 0<W) (hco : A.Coprime W)
    (hb : valid117 u v (A*W) b) (hf : anchors116 u v f) :
    persists117 f (A*W) ↔ hit118 f (A^(4*b)) (W^(4*b)) :=
  exactSupport118 hu hv hc hne hA hd hw hco hb hf

example {u v A p b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hb : valid117 u v (A*p) b) (hf : anchors116 u v f) (hr : regular117 f A p) :
    persists117 f (A*p) ↔ hit118 f (A^(4*b)) p :=
  exactRegular118 hu hv hc hne hA hd hp hpA hb hf hr

example {u v W : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) (hf : anchors116 u v f) :
    test118 f W ↔ persists117 f (pool114 u v*W) :=
  testIff118 hu hv hc hne hw hco hf

example {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hf : anchors116 u v f) :
    survives118 f ↔ ∀ W : ℕ, 0<W → (pool114 u v).Coprime W → test118 f W :=
  testGlobal118 hu hv hc hne hf

example {u v : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∀ f : triple116 u v, anchors116 u v f → ¬survives118 f) ↔
      ∃ W, obstruction118 u v W :=
  common118 hu hv hc hne

example {u v W : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hw : obstruction118 u v W) :
    let P := pool114 u v
    let b := depth117 u v (P*W)
    match113 u v ↔ boundedMatch117 u v (P^(4*b)) :=
  bounded118 hu hv hc hne hw

example {S : Finset ℕ} {n L k : ℕ} {r : ℕ → ℕ}
    (hn : 0<n) (hs : n.primeFactors=S) (hl : 0<L)
    (hk : ∀ p ∈ S, p^(L*(k+1))∣n)
    (hr : ∀ p ∈ S, r p<L) (he : ∀ p ∈ S, n.factorization p ≡ r p [MOD L]) :
    ∃ y : ℕ → ℕ, n=∏ p ∈ S, p^(r p+L*(k+y p)) :=
  factorShift118 hn hs hl hk hr he

example {u v : ℕ} {S : primes118} {c d : values118}
    {X : ℕ → ℕ} {E : ℕ → exps118}
    (hP : 0<pool114 u v) (h : periodicData118 (u:=u) (v:=v) S c d X E)
    {L : ℕ} (hL : 0<L) (k M : ℕ) (hM : 0<M) :
    ∃ y : exps118, eq118 u M
      (term118 S (fun i => c i*d i) (shift118 (E L) y L k)) :=
  shiftLocal118 hP h hL k M hM

example {S : primes118} {a : values118} {L : ℕ}
    (hs : disjoint118 S) (ha : ∀ i, 0<a i) (hl : 0<L) (r y : exps118) (k : ℕ)
    (i : Fin 3) : k < term118 S a (shift118 r y L k) i :=
  bigTerm118 hs ha hl r y k i

example {u : ℕ} {S : primes118} {a : values118}
    (hs : disjoint118 S) (ha : ∀ i, 0<a i) (hf : finiteTerms118 u S a) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ L : ℕ, 0<L → ∀ r y : exps118,
      ¬eq118 u 0 (term118 S a (shift118 r y L k)) :=
  noExact118 hs ha hf

example {u v : ℕ} {f : triple116 u v}
    (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) :
    ∃ (S : primes118) (c d : values118) (E : ℕ → exps118),
      (∀ i : Fin 3, frameProfile118 u v i.val (f i).val (S i) (c i) (d i)) ∧
      apartProfile118 S d ∧ disjoint118 S ∧ (∀ i p, compatibleProfile118 (fun L => E L i p)) ∧
      let a := fun i => c i*d i
      allShifts118 u S a E ∧
      (finiteTerms118 u S a → ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ L : ℕ, 0<L →
        failsHasse118 u S a E L k) :=
  escape118 hv hP hf H

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hfin : finiteness118 u v) :
    (∃ W, obstruction118 u v W) ∨ exception118 u v :=
  dichotomy118 hu hv hc hne hfin

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hfin : finiteness118 u v) (hhasse : sparseHasse118 u v) :
    ∃ W, obstruction118 u v W ∧
      (match113 u v ↔ boundedMatch117 u v
        ((pool114 u v)^(4*depth117 u v (pool114 u v*W)))) :=
  conditional118 hu hv hc hne hfin hhasse

example {r p n i j : ℕ} (hp : p.Prime) (hr : r.Coprime p)
    (he : i ≡ j [MOD p^n]) :
    (r^i)^(p-1) ≡ (r^j)^(p-1) [MOD p^(n+1)] :=
  congrPow118 hp hr he

example {S : Finset ℕ} {n p w N : ℕ} {a b : ℕ → ℕ}
    (hp : p.Prime) (hw : 0<w) (hs : w.primeFactors=S)
    (hco : ∀ r ∈ S, Nat.Coprime r p)
    (he : ∀ r ∈ S, N*w.factorization r+b r ≡ a r [MOD p^n]) :
    (mon118 S a)^(p-1) ≡ (mon118 S b*w^N)^(p-1) [MOD p^(n+1)] :=
  congrMon118 hp hw hs hco he

example {u v p n N : ℕ} {S : Fin 3 → Finset ℕ}
    {c d : Fin 3 → ℕ} {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ}
    {i j : Fin 3} {a b : ℕ → ℕ}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (h : periodicData118 (u:=u) (v:=v) S c d X E)
    (hs : apartProfile118 S d) (hp : p.Prime) (hpj : p∈S j)
    (hj : j.val≠1) (hij : i≠j) (hn : 0<N)
    (he : ∀ r ∈ S i, N*E (p^n) i r+b r ≡ a r [MOD p^n]) :
    let s := (d i^N * mon118 (S i) a)^(p-1)
    let t := (mon118 (S i) b)^(p-1)
    p^(n+1) ≤ costRigid118 u v (N*(p-1)) * (max s t)^2 :=
  exponentBound118 hv hc hne hP h hs hp hpj hj hij hn he

example {u v p : ℕ} {S : Fin 3 → Finset ℕ}
    {c d : Fin 3 → ℕ} {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ} {i j : Fin 3}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (h : periodicData118 (u:=u) (v:=v) S c d X E)
    (hs : apartProfile118 S d) (hp : p.Prime) (hpj : p∈S j)
    (hj : j.val≠1) (hij : i≠j) :
    ∃ r ∈ S i, irrational118 p (fun L => E L i r) :=
  irrationalRow118 hv hc hne hP h hs hp hpj hj hij

example {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hf : anchors116 u v f) :
    survives118 f ↔ alternative118 f :=
  survivor118 hu hv hc hne hf

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∃ W, obstruction118 u v W) ↔
      ¬∃ f : triple116 u v, anchors116 u v f ∧ alternative118 f :=
  main118 hu hv hc hne

example {p : ℕ} {e : ℕ → ℕ} (hp : p.Prime)
    (hc : compatibleProfile118 e) (hi : irrational118 p e)
    {A : Set ℤ} (ha : A.Finite) :
    ∃ h : ℕ, ∀ L : ℕ, 0<L → p^h∣L → ∀ t ∈ A, ¬ (e L : ℤ) ≡ t [ZMOD (L : ℤ)] :=
  avoid118 hp hc hi ha

example {u p r : ℕ} {S : primes118} {a : values118} {E : ℕ → exps118}
    (hp : p.Prime) (hc : compatibleProfile118 (fun L => E L 1 r))
    (hi : irrational118 p (fun L => E L 1 r)) (hl : allShifts118 u S a E)
    (ht : (signedSet118 u S a r).Finite) :
    ∃ h : ℕ, ∀ L : ℕ, 0<L → p^h∣L →
      ∃ b : ℕ, b<L ∧ localOne118 u S a r L b ∧ ¬signedOne118 u S a r L b :=
  signedFailure118 hp hc hi hl ht

example {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f) (hs : survives118 f) :
    ∃ (S : primes118) (a : values118), family118 u v S a ∧
      ∀ j : Fin 3, j.val≠1 → ∀ p ∈ S j, ∃ r ∈ S 1, (signedSet118 u S a r).Finite →
        ∃ h : ℕ, ∀ L : ℕ, 0<L → p^h∣L →
          ∃ b : ℕ, b<L ∧ localOne118 u S a r L b ∧ ¬signedOne118 u S a r L b :=
  signedSurvivor118 hu hv hc hne hf hs

example {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ht : signedFinite118 u v) (hl : onePrimeHasse118 u v) :
    ∃ W, obstruction118 u v W ∧
      (match113 u v ↔ boundedMatch117 u v
        ((pool114 u v)^(4*depth117 u v (pool114 u v*W)))) :=
  skolem118 hu hv hc hne ht hl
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
    print(f'PASS. {sum(n.endswith("118") for n in src)} new modules, {len(report)} public theorems, 0 with compiler trust.')


with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build)+':'+env.get('LEAN_PATH','')
    version = run('lean','--version')
    print(version,end='',flush=True)
    if not args.audit_only:
        print('Rebuilding Stage 118 with earlier stages on LEAN_PATH' if args.prebuilt else 'Rebuilding the dependency graph from source', flush=True)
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
