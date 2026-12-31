from pathlib import Path
from math import gcd
import csv,sympy as s
d=Path(__file__).parent
rows=[r for pat in ('base_*.csv','ref17_*.csv','proj_*.csv','ref29_*.csv') for f in d.glob(pat) for r in csv.DictReader(open(f)) if r['result']=='WITNESS']
pc={};gc={}
def primes(m):
 if m not in pc:pc[m]=[l+1 for l in s.divisors(m) if l>=4 and l+1<2**50 and s.isprime(l+1)]
 return pc[m]
def test(l,A,S,u,J,E):
 L=l-1;G=gcd(A,L);a=(-J*pow(S,-1,G))%G if G>1 else 0
 if l not in gc:gc[l]=int(s.primitive_root(l))
 step=pow(gc[l],G,l);x=pow(2,a,l);xs=pow(x,S,l);stepS=pow(step,S,l)
 w=pow(2,J,l);v=pow(3,E,l)
 for _ in range(L//G):
  if x!=l-1:
   y=(v*pow(x+1,u,l)-1)%l
   if y and pow(y,A,l)==w*xs%l:return True
  x=x*step%l;xs=xs*stepS%l
 return False
for r in rows:
 u,m,A,S,J,E=map(int,(r['u'],r['M'],r['A'],r['S'],r['J'],r['E']))
 assert gcd(J,A)==1 and gcd(J,gcd(m,S))==1 and E%gcd(m,2**51)==0 and gcd(E,gcd(m,u))==1
 for l in primes(m):assert test(l,A,S,u,J,E),(r,l)
 for l in s.factorint(m):
  if l>3 and m%(l-1)==0 and J%l==0:
   y=(pow(3,E+u,l)-1)%l
   assert y and pow(y,A,l)==pow(2,J+S,l),(r,l)
print('All',len(rows),'recorded projection witnesses independently verified against the complete prime lists.')
