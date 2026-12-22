"""Reconstruct the only candidate partner from its central support.

Requires elementary least-index lemma (earlier Pell noninclusion theorem)
and exact valuation formula. Uses neither a bound on D nor full Pell powers.
"""
from math import gcd,prod,isqrt
import middle_rank as m
import endpoint_class as ep

def recover(d,R,limit=None):
    """Decide the global fibre (d,rad(t+1)), with optional safe CF budget.

    Preconditions: d is a positive squarefree integer, R a nonempty tuple
    of distinct primes (not validated by this function).
    With no budget, use the terminating exact fundamental-unit routine.
    Does not use Bennett or Størmer: only middle least-index and valuations.
    Return (status,t) with t supplied iff a positive point exists.
    """
    import quartic_squarefree as q
    if d==1:return "empty",None
    assert d>1 and R
    if limit is None:
        unit=q.fundamental(d)
        ranks=tuple(q.rank_prime(unit,d,p) for p in R)
        k=q.rank_combine(ranks)
        if k is None:return "empty",None
        e=tuple(m.t_valuation(unit,d,r,p)+m.vp(k//r,p) for p,r in zip(R,ranks))
    else:
        status,data=m.signature(d,R,limit)
        if status=="budget":return "budget",None
        if status!="rank_ok":return "empty",None
        unit,k,ranks,e,b=data
    t=prod(p**a for p,a in zip(R,e))-1
    assert t>0
    z=t*(t+2)
    if z%d or isqrt(z//d)**2!=z//d:return "empty",None
    return "point",t

def check(x,S,F,limit=1500):
    d=F[0]*F[2]//gcd(F[0],F[2])**2
    reason,data=m.screen(S,F,limit)
    if reason!="possible":return reason,None
    unit,k,ranks,e,b,k_end=data
    if k%2 not in ep.allowable_indices(d,F[0],F[2],unit):
        return "endpoint_canonical_class",None
    # A true partner MUST have exactly these exponents at the central primes,
    # and it cannot have any prime outside its prescribed central support.
    y=prod(p**a for p,a in zip(S[1],e))-1
    if y==x:return "reconstructed_anchor",y
    assert y>0
    for i in range(3):
        n=y+i;part=1
        for p in S[i]:
            if n%p:return "reconstructed_missing_prime",y
            a=0
            while n%p==0:n//=p;a+=1
            if a%2:part*=p
        if n!=1:return "reconstructed_outside_prime",y
        if part!=F[i]:return "reconstructed_parity",y
    # Positive witness must not be discarded. At this point y differs from x,
    # has exactly the same ordered supports, and satisfies the target parity.
    return "COUNTEREXAMPLE",y

if __name__=="__main__":
    assert __debug__
    x=14506960
    S=((2,5,13,29,37),(7,2072423),(2,3,2417827))
    F=(27898,14506961,2)
    d=F[0]*F[2]//gcd(F[0],F[2])**2
    print("Witness",x,S,F,"D",d*F[1])
    r,data=m.screen(S,F,1500)
    assert r=="possible"
    unit,k,ranks,e,b,k_end=data
    print("d",d,"unit",unit,"k",k,"middle ranks",ranks,"valuations",e,"beta",k_end)
    print("Reconstruction",check(x,S,F))
    assert check(x,S,F)==("reconstructed_anchor",x)
