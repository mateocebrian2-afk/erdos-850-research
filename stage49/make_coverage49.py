from pathlib import Path
import csv
root=Path(__file__).parent
def read(p):return list(csv.DictReader(open(p)))
def load(p):return [r for f in root.glob(p) for r in read(f)]
def key(r):return tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
def parent(r):return tuple(map(int,(r['u'],r['parentM'],r['parentA'],r['parentz'])))
def L(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
base=load('base_*.csv');initial=read(root/'../stage46/FRONTERA46.csv')
proj=load('proj_*.csv');ref17=load('ref17_*.csv');ref29=load('ref29_*.csv')
def entries(rows,child=False):
 return [('('+str(parent(r)).replace(' ','')+','+str(key(r)).replace(' ','')+','+str(r['result']=='WITNESS').lower()+')') if child else '('+str(key(r)).replace(' ','')+','+str(r['result']=='WITNESS').lower()+')' for r in rows]
pre=r'''import Std
namespace Stage49
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
abbrev Chart := Nat × Nat × Nat × Nat
abbrev Status := Chart × Bool
abbrev Projection := Chart × Chart × Bool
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
def activeParents (xs : List Projection) : List Chart := (xs.filter (fun x => x.2.2)).map Prod.fst
def grows (k : Nat) (xs : List Projection) : Bool :=
  xs.all (fun (p,c,w) => !w || A c==k*A p)
def covers (ps : List Chart) (k : Nat) (xs : List Projection) : Bool :=
  sameSet (ps.flatMap (fun p => (children p k).map (fun c => (p,c)))) (xs.map (fun x => (x.1,x.2.1)))
'''
with open(root/'Coverage49.lean','w') as f:
 f.write(pre)
 f.write('def initial : List Chart := '+L(list(map(key,initial)))+'\n')
 def write(name,typ,vals):
  bs=[]
  for i in range(0,len(vals),70):
   b=f'{name}{i//70}';bs.append(b)
   f.write(f'def {b} : List {typ} := [\n'+',\n'.join(vals[i:i+70])+']\n')
  f.write(f'def {name} : List {typ} := '+' ++ '.join(bs)+'\n')
 write('base','Status',entries(base))
 write('p17','Projection',entries(ref17,True))
 write('p19','Projection',entries([r for r in proj if r['k']=='19'],True))
 write('p23','Projection',entries([r for r in proj if r['k']=='23'],True))
 write('p29','Projection',entries(ref29,True))
 f.write('def roots : List Chart := activeParents p17\n')
 f.write('theorem baseCoverage : sameSet initial (base.map Prod.fst)=true := by native_decide\n')
 f.write('theorem coverage17 : covers (active base) 17 p17=true := by native_decide\n')
 for k in (19,23,29):f.write(f'theorem coverage{k} : covers roots {k} p{k}=true := by native_decide\n')
 for k in (17,19,23,29):f.write(f'theorem grow{k} : grows {k} p{k}=true := by native_decide\n')
 f.write('theorem rootValues : roots.all (fun c => A c==2162160 || A c==2882880 || A c==4324320 || A c==8648640)=true := by native_decide\n')
 f.write('theorem counts : (active base).length=17 ∧ roots.length=12 := by native_decide\n')
 for n in ('baseCoverage','coverage17','coverage19','coverage23','coverage29','grow17','grow19','grow23','grow29','rootValues','counts'):f.write('#print axioms '+n+'\n')
 f.write('end Stage49\n')
