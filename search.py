from math import gcd,isqrt
from functools import lru_cache
import sys
def factor(n):
    f={}
    d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1;n//=d
        d+=1
    if n>1:f[n]=1
    return f
def primes(N): return [i for i in range(2,N+1) if len(factor(i))==1 and factor(i).get(i)==1]
@lru_cache(None)
def subgroup(S,q):
    R={1}
    for p in S:
        if p==q:
            R.add(0);continue
        H={1};v=p%q
        while v!=1:H.add(v);v=v*p%q
        R={h*r%q for h in H for r in R}
        if len(R)==q:return R
    return R
def test(g,M,qs):
    D=M-g
    S=factor(D)
    T=factor(g+2*M)
    if not any(e%2==0 and (g==1 or p!=2) for p,e in S.items()):
        return 'middle-valuation'
    if len(T)<2:return 'endpoint-support'
    for q in qs:
        if q==2:continue
        U=subgroup(tuple(S),q);V=subgroup(tuple(T),q)
        if len(U)==q and len(V)==q:continue
        inv=pow(g,-1,q)
        a=M*inv%q
        if not any(
            (c1:=(1+a*(m*m-1))%q) in U and (c1!=0 or m==0)
            and (c0:=(1+a*m*(m+1))%q) in V and (c0!=0 or m==1)
            and (c2:=(1+a*m*(m-1))%q) in V and (c2!=0 or m==q-1)
            for m in range(q)
        ):return q
    return None
if __name__=='__main__':
    lo,hi,Q=map(int,sys.argv[1:])
    qs=primes(Q)
    survivors=[]
    for M in range(lo,hi+1):
        for g in (1,2):
            cert=test(g,M,qs)
            if cert is None:survivors.append((M,g))
            else:print(M,g,cert,flush=True)
    print('survivors',survivors)
