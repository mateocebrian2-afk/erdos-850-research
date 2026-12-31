"""Generate compact, exact finite coverage data from the fresh runs.
No earlier frontier is used to generate the initial or refined charts.
The raw CSV keys and representative labels are checked before encoding."""
from pathlib import Path
from math import gcd
import csv
D=Path(__file__).parent
def read(p):return list(csv.DictReader(open(p)))
def load(p):return [r for f in D.glob(p) for r in read(f)]
def key(r):return tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
def children(p,k):
 u,m,A,z=p;R=m//A
 return [(u,m*k,A,z+i*R) for i in range(k)]+[(u,m*k,A*k,(k*z)%R)]
def validRep(r):
 u,m,A,z=key(r);S=int(r['S'])
 return m%A==0 and 0<=z<m//A and gcd(A,S)==1 and S%(m//A)==z
def flags(expected,rows):
 assert len(rows)==len(expected)==len(set(expected))==len(set(map(key,rows)))
 rs={key(r):r for r in rows};assert set(rs)==set(expected)
 assert all(r['result'] in ('EXCLUDED','WITNESS') and validRep(r) for r in rows)
 return ''.join('1' if rs[k]['result']=='WITNESS' else '0' for k in expected)
def active(expected,f):return [k for k,b in zip(expected,f) if b=='1']
init=[(u,60480,A,z) for u in (5,7) for A in range(6,60481,6) if 60480%A==0 for z in range(60480//A) if gcd(z,gcd(A,60480//A))==1]
f0=flags(init,load('first_*.csv'));w0=active(init,f0)
r11=[c for p in w0 for c in children(p,11)]
f11=flags(r11,load('round_*.csv'));w11=active(r11,f11)
r13=[c for p in w11 for c in children(p,13)]
f13=flags(r13,load('round13_*.csv'));w13=active(r13,f13)
base=[key(r) for r in load('../stage49/base_*.csv') if r['result']=='WITNESS']
assert set(base)<=set(w13) and len(base)==17 and len(w13)==30
extra=[c for c in w13 if c not in set(base)]
assert len(extra)==13 and all(c[2]%210==0 for c in w13)
new17=[c for p in extra for c in children(p,17)]
fextra=flags(new17,load('new17_*.csv'));assert set(fextra)=={'0'}
prior={k:[] for k in (17,19,23,29)}
for pat in ('../stage49/ref17_*.csv','../stage49/proj_*.csv','../stage49/ref29_*.csv'):
 for r in load(pat):prior[int(r['k'])].append(r)
fresh={key(r):r for r in load('aff_*.csv')}
assert len(fresh)==1146 and all(r['result']=='EXCLUDED' and validRep(r) for r in fresh.values())
roots=base;projdata={}
for k in (17,19,23,29):
 expected=[c for p in roots for c in children(p,k)]
 f=flags(expected,prior[k])
 # Every row labelled EXCLUDED has a fresh independent exclusion.
 assert all(c in fresh for c,b in zip(expected,f) if b=='0')
 # No affine witness; any W must be the last (growing) child of its parent.
 assert all(b=='0' or j%(k+1)==k for j,b in enumerate(f))
 projdata[k]=f
 if k==17:
  roots=[p for j,p in enumerate(roots) if f[j*18+17]=='1'];assert len(roots)==12
assert set(fresh)=={key(r) for rr in prior.values() for r in rr if r['result']=='EXCLUDED'}
pre=r'''import Std
namespace Stage50
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
abbrev Chart := Nat × Nat × Nat × Nat
abbrev Flagged := Chart × Bool
def u (c : Chart) := c.1
def m (c : Chart) := c.2.1
def A (c : Chart) := c.2.2.1
def z (c : Chart) := c.2.2.2
def children (c : Chart) (k : Nat) : List Chart :=
  (List.range k).map (fun i => (u c,m c*k,A c,z c+i*(m c/A c))) ++
  [(u c,m c*k,A c*k,(k*z c)%(m c/A c))]
def init : List Chart :=
  [5,7].flatMap fun u =>
    ((List.range 60481).filter (fun A => A≥6 && A%6==0 && 60480%A==0)).flatMap fun A =>
      ((List.range (60480/A)).filter (fun z => z.gcd ((60480/A).gcd A)==1)).map fun z => (u,60480,A,z)
def bits (s : String) : List Bool := s.toList.map (· == '1')
def active (xs : List Chart) (s : String) : List Chart :=
  ((xs.zip (bits s)).filter Prod.snd).map Prod.fst
def sameSet {α : Type} [BEq α] (x y : List α) : Bool :=
  x.length == y.length && x.all (fun v => y.contains v) && y.all (fun v => x.contains v)
def projRows (ps : List Chart) (k : Nat) (s : String) : List ((Chart × Chart) × Bool) :=
  (ps.flatMap (fun p => (children p k).map (fun c => (p,c)))).zip (bits s)
def grows (ps : List Chart) (k : Nat) (s : String) : Bool :=
  (projRows ps k s).all (fun (pc,w) => !w || A pc.2==k*A pc.1)
def activeParents (ps : List Chart) (k : Nat) (s : String) : List Chart :=
  ((projRows ps k s).filter Prod.snd).map (fun x => x.1.1)
'''
def L(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
with open(D/'FullCoverage50.lean','w') as f:
 f.write(pre)
 for nm,fl in [('f0',f0),('f11',f11),('f13',f13),('fextra',fextra)]+[(f'f{k}',v) for k,v in projdata.items()]:
  # Chunk strings for parser friendliness; exact concatenation.
  parts=[fl[i:i+1000] for i in range(0,len(fl),1000)]
  f.write('def '+nm+' : String := '+ ' ++ '.join('"'+s+'"' for s in parts)+'\n')
 f.write('def w0 := active init f0\ndef r11 := w0.flatMap (fun p => children p 11)\ndef w11 := active r11 f11\ndef r13 := w11.flatMap (fun p => children p 13)\ndef w13 := active r13 f13\n')
 f.write('def base17 : List Chart := '+L(base)+'\n')
 f.write('def extra := w13.filter (fun c => !base17.contains c)\ndef extras17 := extra.flatMap (fun c => children c 17)\n')
 f.write('def roots12 := activeParents base17 17 f17\n')
 f.write('theorem fullCounts : init.length=27648 ∧ (bits f0).length=27648 ∧ w0.length=3536 ∧ r11.length=42432 ∧ (bits f11).length=42432 ∧ w11.length=395 ∧ r13.length=5530 ∧ (bits f13).length=5530 ∧ w13.length=30 := by native_decide\n')
 f.write('theorem weakDyadic : w13.all (fun c => A c%210==0)=true := by native_decide\n')
 f.write('theorem extraCoverage : extra.length=13 ∧ extras17.length=234 ∧ (bits fextra).length=234 ∧ (active extras17 fextra).isEmpty=true := by native_decide\n')
 f.write('theorem mainPartition : sameSet w13 (base17++extra)=true := by native_decide\n')
 f.write('theorem mainCounts : base17.length=17 ∧ roots12.length=12 := by native_decide\n')
 for k in (17,19,23,29):
  ps='base17' if k==17 else 'roots12'
  f.write(f'theorem covers{k} : (bits f{k}).length={ps}.length*({k}+1) := by native_decide\n')
  f.write(f'theorem grow{k} : grows {ps} {k} f{k}=true := by native_decide\n')
 f.write('theorem rootValues : roots12.all (fun c => A c==2162160 || A c==2882880 || A c==4324320 || A c==8648640)=true := by native_decide\n')
 for nm in ['fullCounts','weakDyadic','extraCoverage','mainPartition','mainCounts']+[f'{p}{k}' for k in (17,19,23,29) for p in ('covers','grow')]+['rootValues']:
  f.write('#print axioms '+nm+'\n')
 f.write('end Stage50\n')
print('Independent root chain:',len(init),len(w0),len(r11),len(w11),len(r13),len(w13))
print('All 30 A divisible by 210; 13 extra classes checked in',len(new17),'children; all EXCLUDED.')
print('Remaining 17 equal Stage49; all',len(fresh),'prior projection exclusions reproduced with only p>10^8 and 64|E.')
