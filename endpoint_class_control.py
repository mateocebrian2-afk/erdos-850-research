"""Exact controls for canonical endpoint squareclasses."""
from collections import Counter
from math import gcd,prod,isqrt
import endpoint_class as e
import middle_rank as m
import quartic_squarefree as q
import verify_smaller as v
import quartic_anchor_check as a

def controls():
    N=10000;spf=v.sieve(N+2)
    checked=0
    for t in range(1,N+1):
        S=tuple(v.support(t+i,spf) for i in range(3))
        F=tuple(prod(v.sf(t+i,spf)) for i in range(3))
        r,data=m.screen(S,F,1500)
        assert r=="possible"
        unit,k,*_=data
        d=F[0]*F[2]//gcd(F[0],F[2])**2
        assert e.check(S,F,1500,k)=="possible"
        assert (F[2]==2)==(k%2==0)
        # Chebyshev square quotient direct check using actual t.
        T=unit[0]
        if k%2:
            for n,h in ((t,T-1),(t+2,T+1)):
                assert n%h==0 and isqrt(n//h)**2==n//h
        checked+=1
    print("Genuine starts",checked,flush=True)
    spf=q.sieve(200)
    count=0
    for d in range(2,201):
        if q.factor_sf(d,spf) is None:continue
        unit=q.fundamental(d);T,U=unit
        for k in range(1,21):
            A,B=q.unit_power(unit,k,d)
            if k%2:
                for n,h in ((A-1,T-1),(A+1,T+1)):
                    assert n%h==0 and isqrt(n//h)**2==n//h
            else:
                assert e.match(A+1,2) and e.match(A-1,2*d//gcd(d,2)**2)
            count+=1
    print("Exact Pell-index square quotients",count,flush=True)

def scan(N=100000):
    C=Counter();examples={};spf=v.sieve(N+2)
    for x in range(1,N+1):
        S=tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:continue
        for F in v.candidates(x,S,spf):
            r=e.check(S,F)
            C[r]+=1
            if r=="exclude":examples.setdefault(r,(x,S,F))
    print("Baseline canonical split screen",sorted(C.items()),"examples",examples,flush=True)
if __name__=="__main__":
    assert __debug__
    controls()
    scan()
