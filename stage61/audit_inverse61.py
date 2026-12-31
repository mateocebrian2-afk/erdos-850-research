"""Independent label audit for all odd u residues, direct orbit checks for witnesses."""
import csv,glob,math,collections,random,hashlib,zipfile
import sympy as sp
from functools import lru_cache
import sys
sys.path.insert(0,'../stage59')
from audit59 import orbit_ok
def key(r):return int(r['u']),int(r['A']),int(r['z'])
@lru_cache(None)
def primes(m):
    return [int(d+1) for d in sp.divisors(m) if d>=4 and sp.isprime(d+1)]
def check(r):
    u,M,A,z,S,J,E=map(int,(r['u'],r['M'],r['A'],r['z'],r['S'],r['J'],r['E']))
    assert 0<=J<M and 0<=E<M
    assert math.gcd(J,A)==1 and math.gcd(J,math.gcd(M,S))==1 and E%2==0 and math.gcd(E,math.gcd(M,u))==1
    h=math.gcd(M,4096)
    assert E%h==0 or any(E%v==0 and E%(2*v)!=0 and J%math.gcd(M,S)==A*c%math.gcd(M,S) for c in range(3,14) for v in [2**(c-2)])
    assert math.gcd(S,math.gcd(u,M//A))==1
    for p in primes(M):assert orbit_ok(p,A,S,u,J,E),(r,p)
def main():
 for M in (840,2520):
  labels=[(A,z) for A in sp.divisors(M) if A%6==0 for z in range(M//A) if math.gcd(z,math.gcd(A,M//A))==1]
  rows={}
  for f in glob.glob(f'root{M}_*.csv'):
   for x in csv.DictReader(open(f)):
    k=key(x);assert k not in rows
    u,A,z=k;S=int(x['S'])
    assert int(x['M'])==M and u%2==1 and 0<u<M and A%6==0 and M%A==0 and 0<=z<M//A and math.gcd(z,math.gcd(A,M//A))==1
    assert math.gcd(A,S)==1 and S%(M//A)==z
    impossible=math.gcd(S,math.gcd(u,M//A))!=1
    assert (x['result']=='COPRIME')==impossible
    rows[k]=x
  assert len(rows)==len(labels)*(M//2)
  assert all((u,A,z) in rows for u in range(1,M,2) for A,z in labels)
  counts=collections.Counter(r['result'] for r in rows.values())
  print(M,'root labels per u',len(labels),'total',len(rows),counts,flush=True)
  witnesses=[x for x in rows.values() if x['result']=='WITNESS']
  sample=witnesses if M==840 else random.Random(61).sample(witnesses,min(10000,len(witnesses)))
  for x in sample:check(x)
  print(M,'direct witnesses independently verified',len(sample),flush=True)
  exc=[x for x in rows.values() if x['result']=='EXCLUDED']
  with open(f'excluded{M}_61.csv','w') as f:
   w=csv.DictWriter(f,fieldnames=list(next(iter(rows.values()))));w.writeheader();w.writerows(sorted(exc,key=key))
  with open(f'sample{M}_61.csv','w') as f:
   w=csv.DictWriter(f,fieldnames=list(next(iter(rows.values()))));w.writeheader();w.writerows(sample if M==2520 else random.Random(61).sample(sample,2048))
  codes={'WITNESS':'W','COPRIME':'C','EXCLUDED':'X','LIMIT':'L'}
  with open(f'status{M}_61.txt','w') as f:
   for u in range(1,M,2):f.write(''.join(codes[rows[(u,A,z)]['result']] for A,z in labels)+'\n')
  print(M,'status map verified, no omitted labels',flush=True)
if __name__=='__main__':main()
