from pathlib import Path
import csv
D=Path(__file__).parent
def read(p):return list(csv.DictReader(open(p)))
def load(p):return [r for f in D.glob(p) for r in read(f)]
def key(r):return tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
def L(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
base=read(D/'../stage45/RAICES_PENDIENTES.csv')
roots=[tuple(map(int,(r['u'],60480,r['A'],r['z']))) for r in base]
fresh=load('root_*.csv')
prior=load('../stage49/base_*.csv')
aff=load('aff_*.csv')
oldaff=[r for pat in ('../stage49/ref17_*.csv','../stage49/proj_*.csv','../stage49/ref29_*.csv') for r in load(pat) if r['result']=='EXCLUDED']
pre=r'''import Std
namespace Stage50
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
abbrev Chart := Nat × Nat × Nat × Nat
abbrev Status := Chart × Bool
def u (c : Chart) := c.1
def m (c : Chart) := c.2.1
def A (c : Chart) := c.2.2.1
def z (c : Chart) := c.2.2.2
def children (c : Chart) (k : Nat) : List Chart :=
  (List.range k).map (fun i => (u c,m c*k,A c,z c+i*(m c/A c))) ++
  [(u c,m c*k,A c*k,(k*z c)%(m c/A c))]
def sameSet {α : Type} [BEq α] (x y : List α) : Bool :=
  x.length == y.length && x.all (fun v => y.contains v) && y.all (fun v => x.contains v)
def active (xs : List Status) : List Chart := (xs.filter Prod.snd).map Prod.fst
'''
with open(D/'Coverage50.lean','w') as f:
 f.write(pre)
 f.write('def roots : List Chart := '+L(roots)+'\n')
 def write(name,typ,vals):
  bs=[]
  for i in range(0,len(vals),100):
   b=f'{name}{i//100}';bs.append(b)
   f.write(f'def {b} : List {typ} := [\n'+',\n'.join(vals[i:i+100])+']\n')
  f.write(f'def {name} : List {typ} := '+' ++ '.join(bs)+'\n')
 def strows(rs):return ['('+str(key(r)).replace(' ','')+','+str(r['result']=='WITNESS').lower()+')' for r in rs]
 write('descendants','Status',strows(fresh))
 write('affineRows','Status',strows(aff))
 write('oldAffine','Chart',[str(key(r)).replace(' ','') for r in oldaff])
 f.write('def priorWitnesses : List Chart := '+L([key(r) for r in prior if r['result']=='WITNESS'])+'\n')
 f.write('def expected : List Chart := roots.flatMap (fun c => (children c 11).flatMap (fun d => children d 13))\n')
 f.write('theorem rootDivisibility : roots.all (fun c => A c%5040==0)=true := by native_decide\n')
 f.write('theorem freshCoverage : sameSet expected (descendants.map Prod.fst)=true := by native_decide\n')
 f.write('theorem sameWitnesses : sameSet (active descendants) priorWitnesses=true := by native_decide\n')
 f.write('theorem independentAffineCoverage : sameSet oldAffine (affineRows.map Prod.fst)=true := by native_decide\n')
 f.write('theorem allIndependentlyExcluded : (active affineRows).isEmpty=true := by native_decide\n')
 f.write('theorem counts : expected.length=2688 ∧ (active descendants).length=17 ∧ affineRows.length=1146 := by native_decide\n')
 for n in ('rootDivisibility','freshCoverage','sameWitnesses','independentAffineCoverage','allIndependentlyExcluded','counts'):f.write('#print axioms '+n+'\n')
 f.write('end Stage50\n')
