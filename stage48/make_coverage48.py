from pathlib import Path
from collections import defaultdict
import csv
d=Path(__file__).parent
def read(p):return list(csv.DictReader(open(p)))
def key(r):return tuple(int(r[k]) for k in ('u','a','M','A','z'))
def parent(r):return tuple(int(r[k]) for k in ('u','a','parentM','parentA','parentz'))
def L(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
base=read(d/'../stage47/INPUT_FRONTIER46.csv')
F=[r for f in (d/'../stage47').glob('fixed_*.csv') for r in read(f) if int(r['a']) in (37,41,43,47)]
initial=[r for a in (37,41,43,47) for r in read(d/f'../stage47/further_{a}.csv')]
tails=[r for f in d.glob('tail_*.csv') for r in read(f)]
groups=defaultdict(list)
for r in tails:
 if int(r['parentM'])!=8648640:groups[parent(r)].append(r)
pre=r'''import Std
namespace Stage48
set_option maxHeartbeats 0
abbrev Chart := Nat × Nat × Nat × Nat × Nat
abbrev Fixed := Nat × Nat × Nat × Nat
abbrev Entry := Chart × Bool
def u (c : Chart) := c.1
def a (c : Chart) := c.2.1
def m (c : Chart) := c.2.2.1
def A (c : Chart) := c.2.2.2.1
def z (c : Chart) := c.2.2.2.2
def affine (c : Chart) (k : Nat) : List Chart :=
  (List.range k).map fun i => (u c,a c,m c*k,A c,z c+i*(m c/A c))
def children (c : Chart) (k : Nat) : List Chart :=
  affine c k ++ [(u c,a c,m c*k,A c*k,(k*z c)%(m c/A c))]
def sameSet {α : Type} [BEq α] (x y : List α) : Bool :=
  x.length == y.length && x.all (fun v => y.contains v) && y.all (fun v => x.contains v)
def alive (xs : List Entry) : List Chart := (xs.filter Prod.snd).map Prod.fst
'''
with open(d/'Coverage48.lean','w') as f:
 f.write(pre)
 f.write('def base : List (Nat × Nat × Nat) := '+L([tuple(map(int,(r['u'],r['A'],r['z']))) for r in base])+'\n')
 f.write('def af : List Nat := [37,41,43,47]\n')
 f.write('def fExpected : List Chart := base.flatMap fun (u,A,z) => (af.filter (fun a => a.gcd A==1)).map fun a => (u,a,8648640,A,z)\n')
 for name,rows in [('prefixRows',F),('initial',initial),('tails',tails)]:
  if name=='prefixRows':
   vals=[((int(r['u']),int(r['a']),8648640,int(r['A']),int(r['z'])),r['result']=='WITNESS') for r in rows]
  else:
   if name=='tails':rows=[r for r in rows if int(r['parentM'])!=8648640]
   vals=[(key(r),r['result']=='WITNESS') for r in rows]
  names=[]
  for start in range(0,len(vals),100):
   nm=f'{name}{start//100}'
   names.append(nm)
   f.write(f'def {nm} : List Entry := [\n')
   f.write(',\n'.join('('+str(k).replace(' ','')+','+str(w).lower()+')' for k,w in vals[start:start+100]))
   f.write(']\n')
  f.write(f'def {name} : List Entry := '+' ++ '.join(names)+'\n')
 f.write('def expectedAffine : List Chart := (alive prefixRows).flatMap fun c => affine c (a c)\n')
 f.write('def groups : List (Chart × Nat) := '+L([(k,int(v[0]['k'])) for k,v in sorted(groups.items())])+'\n')
 f.write('def expectedTail : List Chart := groups.flatMap fun (c,k) => children c k\n')
 f.write('theorem prefixCoverage : sameSet fExpected (prefixRows.map Prod.fst) = true := by native_decide\n')
 f.write('theorem affineCoverage : sameSet expectedAffine (initial.map Prod.fst) = true := by native_decide\n')
 f.write('theorem tailCoverage : sameSet expectedTail (tails.map Prod.fst) = true := by native_decide\n')
 f.write('theorem allWitnessesRefined : sameSet (alive initial ++ alive tails) (groups.map Prod.fst) = true := by native_decide\n')
 f.write('theorem strictlyIncreasing : groups.all (fun (c,k) => k>1 && m c>0) = true := by native_decide\n')
 for n in ('prefixCoverage','affineCoverage','tailCoverage','allWitnessesRefined','strictlyIncreasing'):f.write('#print axioms '+n+'\n')
 f.write('end Stage48\n')
