from pathlib import Path
from collections import defaultdict
from math import gcd
import csv,sympy as s
d=Path(__file__).parent
P=defaultdict(list);S={}
for f in d.glob('pairs_*.log'):
 for line in open(f):
  if line.startswith('PAIR '):
   u,a,m,A,z,ss,j,e=map(int,line.split()[1:])
   P[(u,a,m,A,z)].append((j,e));S[(u,a,m,A,z)]=ss
rows=[r for f in d.glob('pairs_*.csv') for r in csv.DictReader(open(f))]
def key(r):return tuple(int(r[k]) for k in ('u','a','M','A','z'))
def parent(r):return tuple(int(r[k]) for k in ('u','a','parentM','parentA','parentz'))
def L(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
def eg(a,b):
 if not b:return (a,1,0)
 g,x,y=eg(b,a%b);return(g,y,x-a//b*y)
primes=list(s.primerange(5,100001));gen={}
items=[]
for r in rows:
 k=key(r);p=parent(r)
 if p[2]==8648640:continue
 u,a,M,A,z=k;_,_,m,Ap,zp=p;ss=int(r['S']);mult=int(r['k'])
 g,x,y=eg(Ap,S[p]);assert g==1
 lam=(x*A+y*ss)%m
 assert gcd(lam,m)==1 and (lam*Ap-A)%m==0 and (lam*S[p]-ss)%m==0
 assert len(P[k])==int(r['pairs'])
 ls=[l for l in primes if M%(l-1)==0 and m%(l-1)!=0]
 ls.sort(key=lambda l:((l-1)//gcd(A,l-1),l))
 for l in ls:
  if l not in gen:gen[l]=int(s.primitive_root(l))
 items.append((u,a,m,mult,A,ss,Ap,S[p],lam,[(l,gen[l]) for l in ls],P[p],P[k]))
lean=r'''import Std
namespace Stage48
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def mpow (l x n : Nat) : Nat :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega
structure Table where
  l : Nat
  R : Nat
  xs : List (Nat × Nat)
def table (R S u a l gen : Nat) : Table :=
  let step := mpow l gen R
  let x0 := mpow l 2 a
  let N := (l-1)/(Nat.gcd (l-1) R)
  let xs := (List.range N).filterMap fun i =>
    let x := x0*(mpow l step i)%l
    if x=0 || x=l-1 then none else some (mpow l x S,mpow l (x+1) u)
  ⟨l,R,xs⟩
def ok (T : Table) (j e : Nat) : Bool :=
  let w := mpow T.l 2 (j%(T.l-1))
  let v := mpow T.l 3 (e%(T.l-1))
  T.xs.any fun (xs,wp) =>
    let y := (v*wp+T.l-1)%T.l
    y != 0 && mpow T.l y (T.R%(T.l-1)) == w*xs%T.l
structure Lift where
  u : Nat
  a : Nat
  m : Nat
  k : Nat
  R : Nat
  S : Nat
  Rp : Nat
  Sp : Nat
  lam : Nat
  primes : List (Nat × Nat)
  parent : List (Nat × Nat)
  expected : List (Nat × Nat)
def computeLift (c : Lift) : List (Nat × Nat) :=
  let n := c.m*c.k
  let ts := c.primes.map fun (l,g) => table c.R c.S c.u c.a l g
  c.parent.flatMap fun (j,e) =>
    let j0 := c.lam*j%c.m
    (List.range c.k).flatMap fun i =>
      (List.range c.k).filterMap fun h =>
        let J := j0+i*c.m
        let E := e+h*c.m
        if (J+c.S*c.a)%c.R==0 && J.gcd (n.gcd c.R)==1 &&
          J.gcd (n.gcd c.S)==1 && E.gcd (n.gcd c.u)==1 &&
          ts.all (fun t => ok t J E) then some (J,E) else none
def valid (c : Lift) : Bool :=
  c.lam.gcd c.m==1 && c.lam*c.Rp%c.m==c.R%c.m &&
  c.lam*c.Sp%c.m==c.S%c.m &&
  c.primes.all (fun (l,_) => (c.m*c.k)%(l-1)==0 && c.m%(l-1)!=0)
def check (c : Lift) : Bool := valid c && computeLift c == c.expected
'''
with open(d/'Local48.lean','w') as f:
 f.write(lean)
 for start in range(0,len(items),30):
  b=items[start:start+30];i=start//30
  f.write(f'def batch{i} : List Lift := [\n')
  for u,a,m,k,A,S0,Ap,Sp,lam,ls,pp,exp in b:
   f.write(f'⟨{u},{a},{m},{k},{A},{S0},{Ap},{Sp},{lam},{L(ls)},{L(pp)},{L(exp)}⟩'+(',\n' if (u,a,m,k,A,S0,Ap,Sp,lam,ls,pp,exp)!=b[-1] else '\n'))
  f.write(']\n')
  f.write(f'theorem check{i} : batch{i}.all check = true := by native_decide\n')
  f.write(f'#print axioms check{i}\n')
 f.write('end Stage48\n')
print('local checks',len(items),'prime generators',len(gen))
primecode=r'''import Std
namespace Stage48
set_option maxHeartbeats 0
def mpow (l x n : Nat) : Nat :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega
def primeTest (n : Nat) : Bool :=
  n ≥ 2 && n ≤ 100000 && (List.range 318).all (fun i => i < 2 || n < i*i || n % i != 0)
def checkOrder (l g : Nat) (fac : List Nat) : Bool :=
  primeTest l && g>0 && g<l &&
  fac.all primeTest && fac.foldl (·*·) 1 == l-1 &&
  mpow l g (l-1)==1 &&
  fac.all (fun r => mpow l g ((l-1)/r)!=1)
'''
with open(d/'PrimeCheck48.lean','w') as f:
 f.write(primecode+'def data : List (Nat × Nat × List Nat) := [\n')
 dat=[(l,g,[p for p,e in s.factorint(l-1).items() for _ in range(e)]) for l,g in sorted(gen.items())]
 f.write(',\n'.join(f'({l},{g},{L(fs)})' for l,g,fs in dat))
 f.write(']\ntheorem allOrders : data.all (fun (l,g,fs) => checkOrder l g fs) = true := by native_decide\n#print axioms allOrders\nend Stage48\n')
# Split into smaller standalone Lean modules for concurrent compilation.
import re
source=(d/'Local48.lean').read_text()
pre=source.split('def batch0')[0]
chunks=[x for x in re.split(r'(?=def batch\d+ : List Lift)',source[len(pre):]) if x.strip()]
for i,chunk in enumerate(chunks):
 (d/f'LocalBatch{i:02}.lean').write_text(pre+chunk.removesuffix('end Stage48\n')+'end Stage48\n')
