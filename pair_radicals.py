"""Enumerate every X>1 with rad(X^2-1)<=N. Linux, Python 3.10+, no -O."""
import sys
import multiprocessing as mp
from math import gcd,isqrt,lcm,prod
from collections import Counter
import verify_smaller as v

def strip(B,primes):
    for p in primes:
        while B%p==0:
            B//=p
    return B

def extra(B,cap):
    # Return radical of remaining B if at most cap, else 0.
    m=1
    for p in primes:
        if B==1:break
        if p*m>cap:return 0
        if B%p==0:
            m*=p
            while B%p==0:B//=p
    return m if B==1 else 0

def recover(D,A,B,C):
    P=v.support(C,spf)
    n=lcm(*(v.rank_p(A,B,D,p) for p in P))
    if n==1:return A
    T=1
    for p in v.support(D,spf)+P:
        m=p
        while v.unit_power(A,B,D,n,m)[1]==0:
            T*=p
            m*=p
    w=D*T*T+1
    X=isqrt(w)
    return X if X*X==w else None

def block(bounds):
    lo,hi=bounds
    counts=Counter()
    ans=[]
    for D in range(lo,hi+1):
        P=v.support(D,spf)
        if prod(P)!=D:continue
        counts['D']+=1
        A,B=v.fundamental(D,1000000)
        E=extra(strip(B,P),N//D)
        if not E:continue
        counts['viable_D']+=1
        for C in range(E,N//D+1,E):
            if gcd(C,D)!=1 or prod(v.support(C,spf))!=C:continue
            counts['C']+=1
            X=recover(D,A,B,C)
            if X is None:continue
            R=D*C
            assert X>1 and (X*X-1)%R==0
            assert strip(X*X-1,v.support(R,spf))==1
            ans.append((X,R))
    return lo,hi,counts,ans

def signatures(ans):
    table={}
    repeats=[]
    for X,R in sorted(ans):
        for kind,s,t in [('gap2',X-1,X+1),('adj',(X-1)//2,(X+1)//2)]:
            if kind=='adj' and X%2==0:continue
            r=prod(p for p in v.support(R,spf) if s%p==0)
            q=prod(p for p in v.support(R,spf) if t%p==0)
            key=kind,r,q
            for z in table.get(key,[]):
                repeats.append((kind,r,q,z,s))
            table.setdefault(key,[]).append(s)
    return sorted(repeats)

def rad(n):
    assert n>=1
    return prod(v.distinct_factors(n))

def test_third(repeats):
    cases=0
    for kind,r,q,z,s in repeats:
        gap=1 if kind=="adj" else 2
        assert z<s and rad(z)==rad(s)==r and rad(z+gap)==rad(s+gap)==q
        for offset in ([2,-1] if gap==1 else [1]):
            if z+offset<1:continue
            assert rad(z+offset)!=rad(s+offset)
            cases+=1
    return cases

if __name__=='__main__':
    N,workers=map(int,sys.argv[1:])
    assert 2<=N<=10000000 and workers>=1
    spf=v.sieve(N)
    primes=[p for p in range(2,N+1) if spf[p]==p]
    tasks=[(i,min(i+9999,N)) for i in range(2,N+1,10000)]
    last=1
    totals=Counter()
    found=[]
    with mp.get_context('fork').Pool(workers) as pool:
        for lo,hi,counts,ans in pool.imap(block,tasks):
            assert lo==last+1
            last=hi
            totals.update(counts)
            found.extend(ans)
    assert last==N and len(found)==len(set(X for X,R in found))
    print('N',N,'counts',sorted(totals.items()),'centers',len(found),'max',max(found,default=None))
    repeats=signatures(found)
    print('repeated support pairs',len(repeats))
    for row in repeats:print(*row)
    print('failed third coordinates',test_third(repeats))
    print('largest smaller pair start',max((r[3] for r in repeats),default=0))
