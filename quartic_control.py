"""Small independent exhaustive rank checks and direct height cross-check."""
from math import gcd,isqrt,prod,lcm
from itertools import combinations
from collections import Counter
import quartic_squarefree as q
import quartic_anchor_check as a

def direct_ranks():
    spf=q.sieve(200)
    primes=[p for p in range(2,201) if spf[p]==p]
    checked=combined=0
    for d in range(2,201):
        if q.factor_sf(d,spf) is None:continue
        T,U=q.fundamental(d)
        # Direct modular iteration (without order factorization).
        psets=[]
        for p in primes:
            if gcd(p,d)>1:continue
            base=(T%p,U%p);state=(1,0);k=0;zero=[]
            while True:
                x,y=state
                state=((x*base[0]+d*y*base[1])%p,(x*base[1]+y*base[0])%p)
                k+=1
                if state[0]==0:zero.append(k)
                if state==(1,0):break
                assert k<=p*p
            rank=q.rank_prime((T,U),d,p)
            assert rank==(zero[0] if zero else None)
            assert zero==([] if rank is None else list(range(rank,k+1,2*rank)))
            psets.append((p,rank,k,tuple(zero)));checked+=1
        # Compare simultaneous ranks for small pairs by direct intersection.
        for p,r,h,z in psets[:8]:
            for p2,r2,h2,z2 in psets[:8]:
                if p>=p2:continue
                kmax=lcm(h,h2)
                b=next((k for k in range(1,kmax+1)
                        if (k-1)%h+1 in z and (k-1)%h2+1 in z2),None)
                assert b==q.rank_combine((r,r2))
                combined+=1
    print("Direct modular periods",checked,"combined ranks",combined,flush=True)

def direct_scan(path,N=1000000):
    M,points=a.load_points(path)
    spf=q.sieve(N+2)
    def sf(n):
        ans=1
        while n>1:
            p=spf[n];e=0
            while n%p==0:n//=p;e^=1
            if e:ans*=p
        return ans
    D0,D1=sf(1),sf(2)
    direct=set()
    for t in range(1,N+1):
        D2=sf(t+2)
        D=D0*D1*D2//gcd(D0,D2)**2
        if D<=M:direct.add((D,t,D1))
        D0,D1=D1,D2
    expected={row for row in points if row[1]<=N}
    assert direct==expected,(len(direct),len(expected),direct-expected,expected-direct)
    print("Direct scan through",N,"with D <=",M,"matches",len(direct),"points",flush=True)

def residual_patterns(path):
    from ast import literal_eval
    _,points=a.load_points(path)
    patterns={}
    for line in open("multi_survivors.log"):
        if line.startswith("("):
            F=literal_eval(line.split(")")[0]+")")
            D=F[0]*F[1]*F[2]//gcd(F[0],F[2])**2
            y=[t for n,t,b in points if n==D and a.support_data(t)[1]==F]
            assert len(y)==1
            patterns[F]=y[0]
    assert len(patterns)==13
    for F,y in patterns.items():print("Pattern",F,"unique start",y,flush=True)

if __name__=="__main__":
    assert __debug__
    direct_ranks()
    direct_scan("quartic_1m.log")
    residual_patterns("quartic_1m.log")
