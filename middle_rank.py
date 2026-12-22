"""Global middle-rank signature + endpoint synchronization.

Uses Bennett Theorem 2.2 (including exception) and Størmer.
For any genuine t with d=sf(t(t+2)), R=rad(t+1):
the Pell index k is the first positive k with R|T_k.
All rejections are exact; a fundamental-unit budget is undecided.
"""
from functools import lru_cache
from math import gcd,lcm,prod
import quartic_squarefree as q
import verify_smaller as v

def vp(n,p):
    assert n>0 and p>1
    e=0
    while n%p==0:n//=p;e+=1
    return e

def t_valuation(unit,d,r,p):
    """Exact v_p(T_r) from modular powers; terminates since T_r>0."""
    e=0;M=p
    while q.unit_power(unit,r,d,M)[0]==0:
        e+=1;M*=p
    return e

@lru_cache(maxsize=16384)
def signature(d,R,limit=1500):
    """Return (status, data). R a nonempty tuple of central support primes.

    data=(unit,k,ranks,valuations,b_pred) if the rank system is consistent.
    """
    if d==1:return "square_pair",None
    unit=v.fundamental(d,limit)
    if unit is None:return "budget",None
    ranks=tuple(q.rank_prime(unit,d,p) for p in R)
    if any(r is None for r in ranks):return "middle_no_rank",ranks
    k=q.rank_combine(ranks)
    if k is None:return "middle_rank_incompatible",ranks
    assert all(k%r==0 and k//r%2==1 for r in ranks)
    e=tuple(t_valuation(unit,d,r,p)+vp(k//r,p) for p,r in zip(R,ranks))
    assert min(e)>=1
    b=prod(p for p,a in zip(R,e) if a%2)
    return "rank_ok",(unit,k,ranks,e,b)

def screen(S,F,limit=1500):
    """Return (reason, data); never exclude a budget or feasible outcome."""
    d=F[0]*F[2]//gcd(F[0],F[2])**2
    R=S[1]
    assert R and F[1]>0 and prod(p for p in R if F[1]%p==0)==F[1]
    reason,data=signature(d,R,limit)
    if reason!="rank_ok":return reason,data
    unit,k,ranks,e,predicted=data
    # Bennett: if b>1, k=alpha(b); b=1 forces k in {1,2}.
    b=F[1]
    if b==1:
        if k not in (1,2):return "middle_square_index",data
    elif lcm(*(r for p,r in zip(R,ranks) if b%p==0))!=k:
        return "middle_parity_rank_coverage",data
    if predicted!=b:return "middle_valuation_parity",data
    # Størmer on the endpoint product forces the minimum index where C|U_k.
    C=tuple(p for p in sorted(set(S[0]+S[2])) if d%p!=0)
    k_end=lcm(*(v.rank_p(*unit,d,p) for p in C))
    if k_end!=k:return "middle_endpoint_index",data+(k_end,)
    return "possible",data+(k_end,)

def endpoint_old(S,F,limit):
    """Previous endpoint-only Størmer modular check; no other pair used."""
    d=F[0]*F[2]//gcd(F[0],F[2])**2
    if d==1:return "outside"
    f=v.fundamental(d,limit)
    if f is None:return "budget"
    A,B=f;P=tuple(sorted(set(S[0]+S[2])))
    if not v.strip_smooth(B,P):return "outside"
    k=lcm(*(v.rank_p(A,B,d,p) for p in P if d%p!=0))
    Q=tuple(sorted(set().union(*S,(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47))))
    M=2*prod(Q)
    X,Y=v.unit_power(A,B,d,k,M)
    z=X-1
    if any(((z+h)%p==0)!=(p in S[h]) for h in range(3) for p in Q):
        return "mod_excluded"
    return "possible"
