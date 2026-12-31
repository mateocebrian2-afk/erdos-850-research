from math import isqrt
from pathlib import Path
import sympy as s
import sys
M0=8648640
ks=[int(k) for k in sys.argv[1:]] or [1,17,19,23]
ms=[M0*k for k in ks]
ps=sorted({d+1 for m in ms for d in s.divisors(m) if d>=4 and s.isprime(d+1)})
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
def primeTest (n r : Nat) : Bool :=
  n ≥ 2 && r*r ≤ n && n < (r+1)*(r+1) &&
  (List.range (r+1)).all (fun i => i < 2 || n % i != 0)
structure PData where
  l : Nat
  r : Nat
  g : Nat
  fac : List Nat
def check (x : PData) : Bool :=
  primeTest x.l x.r && x.g > 0 && x.g < x.l &&
  x.fac.all (fun r => primeTest r (if r<4 then 1 else if r<9 then 2 else if r<16 then 3 else if r<25 then 4 else if r<36 then 5 else if r<49 then 6 else if r<64 then 7 else 8)) &&
  x.fac.foldl (·*·) 1 == x.l-1 &&
  mpow x.l x.g (x.l-1)==1 &&
  x.fac.all (fun r => mpow x.l x.g ((x.l-1)/r)!=1)
'''
with open('PrimeCheck49.lean','w') as f:
 f.write(preamble)
 data=[]
 for l in ps:
  fac=[p for p,e in s.factorint(l-1).items() for _ in range(e)]
  data.append(f'⟨{l},{isqrt(l)},{int(s.primitive_root(l))},{leanlist(fac)}⟩')
 for i in range(0,len(data),70):
  b=i//70;f.write(f'def batch{b} : List PData := [\n'+',\n'.join(data[i:i+70])+']\n')
  f.write(f'theorem primeBatch{b} : batch{b}.all check=true := by native_decide\n#print axioms primeBatch{b}\n')
 f.write('end Stage49\n')
Path('prime_data49.txt').write_text('\n'.join(map(str,ps))+'\n')
print('periods',ms,'primes',len(ps))
