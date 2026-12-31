from pathlib import Path
from math import gcd,isqrt
import csv,glob,sympy as s
m=8648640;k=17;M=m*k;Ap=665280;Sp=59;zp=7
ps=[d+1 for d in s.divisors(M) if d>=4 and m%d!=0 and s.isprime(d+1)]
gen={l:int(s.primitive_root(l)) for l in ps}
def eg(a,b):
 if not b:return(a,1,0)
 g,x,y=eg(b,a%b);return(g,y,x-a//b*y)
rows=[r for f in glob.glob('ref17_*.csv') for r in csv.DictReader(open(f)) if int(r['u'])==7 and int(r['parentA'])==Ap and int(r['parentz'])==zp]
assert len(rows)==18 and all(r['result']=='EXCLUDED' for r in rows)
def leanlist(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
preamble=r'''import Std
namespace Stage49
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def mpow (l x n : Nat) : Nat :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega
structure PrimeTest where
  l : Nat
  G : Nat
  N : Nat
  inv : Nat
  step : Nat
def test (R S u J E : Nat) (p : PrimeTest) : Bool :=
  let a := (p.G - (J%p.G*p.inv)%p.G)%p.G
  let x0 := mpow p.l 2 a
  let w := mpow p.l 2 (J%(p.l-1))
  let v := mpow p.l 3 (E%(p.l-1))
  (List.range p.N).any fun i =>
    let x := x0*(mpow p.l p.step i)%p.l
    let y := (v*(mpow p.l (x+1) u)+p.l-1)%p.l
    x != p.l-1 && y != 0 &&
    mpow p.l y (R%(p.l-1)) == w*(mpow p.l x (S%(p.l-1)))%p.l
structure Lift where
  A : Nat
  S : Nat
  z : Nat
  lam : Nat
  tests : List PrimeTest
def parentPairs : List (Nat × Nat) := [(3092459,8281920),(7416779,8281920)]
def survives (c : Lift) : Bool :=
  parentPairs.any fun (j,e) =>
    (List.range 17).any fun i =>
      (List.range 17).any fun h =>
        let J := c.lam*j%8648640+i*8648640
        let E := e+h*8648640
        J.gcd c.A==1 && J.gcd (Nat.gcd 147026880 c.S)==1 && E.gcd 7==1 &&
        c.tests.all (fun p => test c.A c.S 7 J E p)
def valid (c : Lift) : Bool :=
  c.lam.gcd 8648640==1 && c.lam*665280%8648640==c.A%8648640 &&
  c.lam*59%8648640==c.S%8648640 &&
  c.tests.all (fun p => p.G==Nat.gcd c.A (p.l-1) && p.N*p.G==p.l-1 &&
    (c.S*p.inv)%p.G==1%p.G &&
    147026880%(p.l-1)==0 && 8648640%(p.l-1)!=0)
def check (c : Lift) : Bool := valid c && !survives c
'''
with open('Special49.lean','w') as f:
 f.write(preamble)
 v=[]
 for r in rows:
  A,S,z=map(int,(r['A'],r['S'],r['z']));g,x,y=eg(Ap,Sp);assert g==1;lam=(x*A+y*S)%m
  tests=[]
  for l in sorted(ps,key=lambda l:((l-1)//gcd(A,l-1),l)):
   G=gcd(A,l-1);N=(l-1)//G;inv=pow(S,-1,G) if G>1 else 0;step=pow(gen[l],G,l)
   tests.append('⟨'+','.join(map(str,(l,G,N,inv,step)))+'⟩')
  v.append(f'⟨{A},{S},{z},{lam},['+','.join(tests)+']⟩')
 for i in range(0,len(v),3):
  b=i//3;f.write(f'def batch{b} : List Lift := [\n'+',\n'.join(v[i:i+3])+']\n')
  f.write(f'theorem local{b} : batch{b}.all check=true := by native_decide\n#print axioms local{b}\n')
 f.write('end Stage49\n')
