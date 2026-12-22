"""Exhaustive small genuine triples and direct lifting checks."""
from math import gcd,prod
from collections import Counter
import middle_rank as m
import quartic_squarefree as q
import verify_smaller as v

def controls():
    N=10000;spf=v.sieve(N+2);cts=Counter()
    for t in range(1,N+1):
        S=tuple(v.support(t+i,spf) for i in range(3))
        F=tuple(prod(v.sf(t+i,spf)) for i in range(3))
        status,data=m.screen(S,F,1500)
        assert status=="possible",(t,S,F,status,data)
        unit,k,ranks,e,b,k_end=data
        d=F[0]*F[2]//gcd(F[0],F[2])**2
        assert q.unit_power(unit,k,d)[0]==t+1
        assert e==tuple(m.vp(t+1,p) for p in S[1])
        cts["b1" if F[1]==1 else "b_gt1"]+=1
        cts["k_gt1" if k>1 else "k1"]+=1
    print("Genuine starts",N,sorted(cts.items()),flush=True)
    spf=v.sieve(200)
    checks=0
    for d in range(2,101):
        if q.factor_sf(d,spf) is None:continue
        unit=q.fundamental(d)
        # Exact integer powers, not the modular valuation algorithm.
        for p in range(2,52):
            if spf[p]!=p or d%p==0:continue
            r=q.rank_prime(unit,d,p)
            if r is None:continue
            for j in (1,3,5,7,9,15):
                T=q.unit_power(unit,r*j,d)[0]
                base=q.unit_power(unit,r,d)[0]
                assert m.vp(T,p)==m.vp(base,p)+m.vp(j,p)
                assert m.t_valuation(unit,d,r,p)==m.vp(base,p)
                checks+=1
    print("Direct valuation-lifting checks",checks,flush=True)
if __name__=="__main__":
    assert __debug__
    controls()
