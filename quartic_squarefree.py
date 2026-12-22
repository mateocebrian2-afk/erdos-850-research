"""Enumerate all t>0 with sf(t(t+1)(t+2)) <= N via Bennett's theorem.

Bennett, Lucas' square pyramid problem revisited, Theorem 2.2:
for coprime squarefree b,d>0, b^2 u^4-d v^2=1 with u,v>0:
if b=1 then u^2 in {T_1,T_2}; if b>1 then b u^2=T_alpha(b),
where T_k is the first coordinate of the positive Pell units and
alpha(b) is the smallest positive index with b|T_k.
The theorem's exceptional (1,1785) is explicitly included via T_1,T_2.

No upper height cutoff and no unproved search bound.
"""
from array import array
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt,lcm,prod
import argparse
import multiprocessing as mp

def sieve(n):
    spf=array('I',range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p]==p:
            for j in range(p*p,n+1,p):
                if spf[j]==j:spf[j]=p
    return spf

def factor_sf(n,spf):
    f=[]
    while n>1:
        p=spf[n];n//=p
        if n%p==0:return None
        f.append(p)
    return tuple(f)

def fundamental(d):
    """Exact continued fractions until the first convergent of norm +1."""
    a0=isqrt(d)
    assert a0*a0!=d and d>1
    m=0;q=1;a=a0
    P0,P1=0,1;Q0,Q1=1,0
    k=0
    while True:
        P0,P1=P1,a*P1+P0
        Q0,Q1=Q1,a*Q1+Q0
        k+=1
        m=q*a-m;q=(d-m*m)//q;a=(a0+m)//q
        if q==1 and k%2==0:
            assert P1*P1-d*Q1*Q1==1
            return P1,Q1

def mul(a,b,d,M=None):
    x,y=a;z,w=b
    h=x*z+d*y*w;j=x*w+y*z
    return (h,j) if M is None else (h%M,j%M)

def unit_power(unit,k,d,M=None):
    r=(1,0)
    if M is not None:unit=tuple(a%M for a in unit)
    while k:
        if k&1:r=mul(r,unit,d,M)
        k//=2
        if k:unit=mul(unit,unit,d,M)
    return r

@lru_cache(None)
def distinct_factors(n):
    f=[];p=2
    while p*p<=n:
        if n%p==0:
            f.append(p)
            while n%p==0:n//=p
        p+=1 if p==2 else 2
    if n>1:f.append(n)
    return tuple(f)

def rank_prime(unit,d,p):
    """a with T_k=0 mod p iff k=a mod 2a, or None if never."""
    T,U=unit
    if p==2:return 1 if T%2==0 else None
    if d%p==0:return None
    g=mul((T%p,U%p),(T%p,U%p),d,p)
    h=p-(1 if pow(d%p,(p-1)//2,p)==1 else -1)
    assert unit_power(g,h,d,p)==(1,0)
    for ell in distinct_factors(h):
        while h%ell==0 and unit_power(g,h//ell,d,p)==(1,0):h//=ell
    if h%2:return None
    a=h//2
    if unit_power(g,a,d,p)!=(p-1,0):return None
    return a

def rank_combine(ranks):
    if any(a is None for a in ranks):return None
    if len({a&-a for a in ranks})!=1:return None
    return lcm(*ranks)

# Modular square test before constructing giant Pell values.
MODS=(16,9,5,7,11,13,17,19,23,29,31,37,41,43,47)
M=prod(MODS)
SQUARES=tuple({z*z%m for z in range(m)} for m in MODS)

def emit_if_square(T,b,d):
    assert T%b==0
    z=T//b;u=isqrt(z)
    if u*u!=z:return None
    # T=t+1. Both coordinates of the Pell solution positive imply t>=1.
    t=T-1;n=b*d
    assert t>0
    v=isqrt(t*(t+1)*(t+2)//n)
    assert t*(t+1)*(t+2)==n*v*v
    return n,t,b

def block(ab):
    lo,hi=ab;rows=[];counts=Counter()
    for d in range(lo,hi+1):
        if facts[d] is None:continue
        counts["squarefree_d"]+=1
        unit=fundamental(d);T,U=unit
        # The b=1 theorem includes the exceptional two-solution case.
        for X in (T,2*T*T-1):
            counts["b1_tests"]+=1
            row=emit_if_square(X,1,d)
            if row:rows.append(row)
        ranks={}
        for b in range(2,N//d+1):
            if facts[b] is None or gcd(b,d)!=1:continue
            counts["b_gt1_pairs"]+=1
            for p in facts[b]:
                if p not in ranks:ranks[p]=rank_prime(unit,d,p)
            a=rank_combine(tuple(ranks[p] for p in facts[b]))
            if a is None:
                counts["no_rank"]+=1;continue
            r=unit_power(unit,a,d,b*M)[0]
            assert r%b==0
            if any(r//b%m not in sq for m,sq in zip(MODS,SQUARES)):
                counts["mod_nonsquare"]+=1;continue
            counts["exact_tests"]+=1
            X,Y=unit_power(unit,a,d)
            assert X*X-d*Y*Y==1
            row=emit_if_square(X,b,d)
            if row:rows.append(row)
            else:counts["exact_nonsquare"]+=1
    counts["solutions"]=len(rows)
    assert counts["b_gt1_pairs"]==sum(counts[k] for k in ("no_rank","mod_nonsquare","exact_tests"))
    return lo,hi,counts,rows

def run(n,workers,blocksize):
    global N,facts
    N=n;spf=sieve(N);facts=[None]+[factor_sf(i,spf) for i in range(1,N+1)]
    tasks=[(i,min(i+blocksize-1,N)) for i in range(2,N+1,blocksize)]
    totals=Counter();rows=[];last=1
    with mp.get_context("fork").Pool(workers) as pool:
        for lo,hi,C,R in pool.imap(block,tasks):
            assert lo==last+1
            print("Block",lo,hi,sorted(C.items()),flush=True)
            last=hi;totals.update(C);rows.extend(R)
    assert last==N
    assert len(rows)==len(set(rows))==totals["solutions"]
    # Independent count of all divisor pairs (b,d), d>1, for squarefree n.
    assert sum((1<<len(f))-1 for f in facts[1:] if f is not None)==totals["squarefree_d"]+totals["b_gt1_pairs"]
    print("Totals",sorted(totals.items()),flush=True)
    for row in sorted(rows):print("Point",*row,flush=True)
    print("Distinct_D",len({r[0] for r in rows}),flush=True)
    print("Max_start",max((r[1] for r in rows),default=0),flush=True)
    print("Completed",N,flush=True)
    return rows

if __name__=="__main__":
    assert __debug__
    a=argparse.ArgumentParser()
    a.add_argument("--max-D",type=int,default=100000)
    a.add_argument("--workers",type=int,default=7)
    a.add_argument("--block-size",type=int,default=10000)
    args=a.parse_args()
    assert args.max_D>=2 and args.workers>0 and args.block_size>0
    run(args.max_D,args.workers,args.block_size)
