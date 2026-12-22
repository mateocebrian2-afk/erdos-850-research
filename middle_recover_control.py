"""Independent direct modular-period + exact-power checks of global recovery."""
from itertools import combinations
from math import prod
from collections import Counter
import middle_reconstruct as rec
import quartic_squarefree as q
import quartic_anchor_check as a

def direct(d,R):
    unit=q.fundamental(d);M=prod(R)
    T,U=unit;A,B=1,0;n=0
    while True:
        A,B=(A*T+d*B*U)%M,(A*U+B*T)%M;n+=1
        if A==0:
            X,_=q.unit_power(unit,n,d)
            z=X
            for p in R:
                while z%p==0:z//=p
            return ("point",X-1) if z==1 else ("empty",None)
        if (A,B)==(1,0):return "empty",None

def run():
    spf=q.sieve(60);C=Counter()
    for d in range(2,61):
        if q.factor_sf(d,spf) is None:continue
        primes=[p for p in (2,3,5,7,11,13,17,19) if d%p!=0]
        for j in (1,2):
            for R in combinations(primes,j):
                expected=direct(d,R)
                assert rec.recover(d,R)==expected
                C[expected[0]]+=1
    print("Independent finite-period fibres",sorted(C.items()),flush=True)
    _,points=a.load_points("quartic_5m.log")
    for D,t,b in points:
        S,F=a.support_data(t);d=D//b
        assert rec.recover(d,S[1])==("point",t)
    print("All",len(points),"genuine quartic anchors recovered, maximum",max(t for D,t,b in points),flush=True)
    R=(7,2072423);d=13949
    assert rec.recover(d,R)==("empty",None)
    print("Large fibre",d,R,"proved empty",flush=True)
if __name__=="__main__":
    assert __debug__
    run()
