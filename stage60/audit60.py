"""Audit exact chart coverage, no skipped/limited exclusion, independent direct witnesses."""
import csv,glob,math,collections,sympy as sp
from functools import lru_cache
import sys
sys.path.insert(0,'../stage59')
from audit59 import orbit_ok,root
@lru_cache(None)
def primes(m):
    return [int(d+1) for d in sp.divisors(m) if 4<=d and d+1<100000000 and sp.isprime(d+1)]
def row(x):return {k:int(v) if k!='result' else v for k,v in x.items()}
def load(p):
    return [row(x) for f in sorted(glob.glob(p)) for x in csv.DictReader(open(f)) if None not in x.values()]
def key(r):return r['u'],r['M'],r['A'],r['z']
def parent(r):return r['u'],r['parentM'],r['parentA'],r['parentz']
def children(u,m,A,z,k):
    assert m%k and sp.isprime(k)
    R=m//A
    return {(u,m*k,A,z+i*R) for i in range(k)}|{(u,m*k,k*A,k*z%R)}
def check(r):
    u,M,A,z,S,J,E=(r[k] for k in ('u','M','A','z','S','J','E'))
    assert M%A==0 and S%(M//A)==z and math.gcd(A,S)==1
    assert 0<=J<M and 0<=E<M and math.gcd(J,A)==1 and math.gcd(J,math.gcd(M,S))==1
    req=8 if A%5 else 32 if A%7 else 64
    assert E%req==0 and math.gcd(E,u)==1
    h=math.gcd(M,4096)
    assert E%h==0 or any(E%v==0 and E%(2*v)!=0 and (J+S*a)%math.gcd(M,A)==0 and (5*E+u*v)%math.gcd(h,8*v)==0 for a,v in [(5,8),(7,32),(11,512),(13,2048)])
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61):
        if M%p==0 and M%(p-1)==0 and J%p==0:
            y=(pow(3,E+u,p)-1)%p
            assert y and pow(y,A,p)==pow(2,J+S,p),(r,p,'q')
    for p in primes(M):assert orbit_ok(p,A,S,u,J,E),(r,p,'local')
def main():
    old={key(r):r for r in (row(x) for x in csv.DictReader(open('../stage59/frontier59_retry.csv')))}
    assert len(old)==1302
    expected=set()
    for P in old:expected|=children(*P,13)
    assert len(expected)==14*len(old)
    rows=load('round13_*.csv')
    result={}
    for r in rows:
        k=key(r);assert k not in result and parent(r) in old and k in children(*parent(r),13)
        assert r['result'] in ('EXCLUDED','LIMIT','WITNESS')
        assert r['result']!='EXCLUDED' or r['parentComplete']==1
        result[k]=r
    assert set(result)==expected
    print('full stream coverage',len(result),flush=True)
    for u in (3,9):print(u,collections.Counter(r['result'] for r in rows if r['u']==u),flush=True)
    ws=[r for r in rows if r['result']=='WITNESS']
    for r in ws:check(r)
    print('independently verified stream witnesses',len(ws),flush=True)
    # Combine only distinct, completed pilot reruns. Never replace a proved exclusion by LIMIT or a witness.
    pilots=load('maskpilot_*.csv')
    for r in pilots:
        k=key(r);assert k in result and parent(r)==parent(result[k])
        assert r['result']!='EXCLUDED' or r['parentComplete']==1
        prior=result[k]
        if r['result']=='WITNESS':
            check(r);assert prior['result']!='EXCLUDED',(prior,r)
        if r['result']=='EXCLUDED':assert prior['result']!='WITNESS',(prior,r)
        if prior['result']=='LIMIT' and r['result']!='LIMIT':result[k]=r
    print('pilot processed',len(pilots),flush=True)
    for u in (3,9):print('combined',u,collections.Counter(r['result'] for r in result.values() if r['u']==u),flush=True)
    pending=[r for r in result.values() if r['result']!='EXCLUDED']
    print('open',len(pending),'parents',len(set(parent(r) for r in pending)),flush=True)
    with open('frontier60.csv','w') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(sorted(pending,key=key))
if __name__=='__main__':main()
