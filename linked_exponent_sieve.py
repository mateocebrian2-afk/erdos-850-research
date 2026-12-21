"""Simultaneous 2-primary exponent constraints for Erdos #850.

Imports the upstream parity candidate generator and 2-primary discrete logs,
then couples the existing support-prime congruences with an external prime.
No height cutoff on the putative partner, and no heuristic exclusions.
"""
from functools import lru_cache
from collections import Counter
from math import prod
from itertools import product
import argparse
import verify_smaller as v
import legendre_rank_check as rank
import support_residue_sieve as old

# Primes not in any support are selected at run time. Only moduli with
# at least two factors of 2 in q-1 are useful for this stage.
EXTERNAL = (5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,233,241,257)

@lru_cache(maxsize=100000)
def log2(a,q):
    return rank.two_log(a%q,q)[0]

def exponent(q):
    return ((q-1)&-(q-1)).bit_length()-1

def normalize(a,b,k):
    """Normalize row a.u=b mod 2^k; None means inconsistent."""
    n=1<<k
    a=tuple(x%n for x in a)
    b%=n
    while k and not any(x&1 for x in a):
        if b&1:return None
        a=tuple(x//2 for x in a)
        b//=2
        k-=1
    return a,b,k

def feasible(rows):
    """Exact solvability of simultaneous affine linear congruences mod 2^k."""
    cur=[]
    for a,b,k in rows:
        t=normalize(a,b,k)
        if t is None:return False
        if t[2]:cur.append(t)
    while cur:
        i=max(range(len(cur)),key=lambda i:cur[i][2])
        a,b,k=cur.pop(i)
        j=next(j for j,x in enumerate(a) if x&1)
        n=1<<k
        inv=pow(a[j],-1,n)
        a=tuple(x*inv%n for x in a)
        b=b*inv%n
        nxt=[]
        for c,d,h in cur:
            z=c[j]
            t=normalize(tuple(x-z*y for x,y in zip(c,a)),d-z*b,h)
            if t is None:return False
            if t[2]:nxt.append(t)
        cur=nxt
    return True

def system(S,W):
    """Constraints on u where exponent differences z = w + 2u."""
    out=[]
    for i,sp in enumerate(S):
        rows=[]
        for j,sq in enumerate(S):
            if i==j:continue
            for q in sq:
                if q==2:continue
                k=exponent(q)
                l=tuple(log2(p%q,q) for p in sp)
                rows.append((tuple(2*a for a in l),-sum(a*b for a,b in zip(l,W[i])),k))
        out.append(tuple(rows))
    return tuple(out)

def candidate_data(x,S,F,spf):
    # Each w_p is parity of v_p(y+i)-v_p(x+i).
    xmask=old.masks(S,tuple(prod(v.sf(x+i,spf)) for i in range(3)))
    fmask=old.masks(S,F)
    W=tuple(tuple(((a^b)>>j)&1 for j in range(len(s))) for a,b,s in zip(xmask,fmask,S))
    return fmask,W,system(S,W)

def coset_image(rows,a,const,k):
    """Image of an affine character on a nonempty solution lattice."""
    assert feasible(rows)
    prefix=0
    for h in range(1,k+1):
        bit=1<<(h-1)
        low=feasible(rows+((a,prefix-const,h),))
        high=feasible(rows+((a,prefix+bit-const,h),))
        assert low or high
        if low and high:
            # Image is a coset of a subgroup of Z/2^k. If both lifts
            # occur, no further 2-adic digits can be forced.
            return set(range(prefix,1<<k,bit))
        if high:prefix+=bit
    return {prefix}

def projected_logs(Si,w,rows,q):
    """Attainable character logs of y_i/x_i at q, with all prior constraints."""
    k=exponent(q)
    l=tuple(log2(p%q,q) for p in Si)
    const=sum(a*b for a,b in zip(l,w))
    a=tuple(2*z for z in l)
    return coset_image(rows,a,const,k)

def allowed_start_residues(x,S,fmask,W,rows,q):
    """Possible start residues modulo q under support and linked characters."""
    if any(q in s for s in S):raise ValueError("q must avoid all supports")
    allowed=[]
    for i in range(3):
        targets=projected_logs(S[i],W[i],rows[i],q)
        inv=pow((x+i)%q,-1,q)
        allowed.append({r for r in old.coordinate_residues(S[i],fmask[i],q) if log2(r*inv%q,q) in targets})
    return {r for r in allowed[0] if (r+1)%q in allowed[1] and (r+2)%q in allowed[2]}

def first_failure(x,S,F,spf,external=EXTERNAL):
    fmask,W,rows=candidate_data(x,S,F,spf)
    if not all(feasible(r) for r in rows):
        return "support_joint",None
    union=set().union(*S)
    for q in external:
        if q in union:continue
        if not allowed_start_residues(x,S,fmask,W,rows,q):
            # Distinguish merely adding a modulus from a genuine linkage gain.
            return ("linked_prime" if old.possible(S,fmask,q) else "new_prime"),q
    return None

def selfcheck():
    from random import Random
    rng=Random(850)
    for _ in range(700):
        n=rng.randrange(1,5)
        rows=[(tuple(rng.randrange(-8,9) for j in range(n)),rng.randrange(-8,9),rng.randrange(1,4))
              for t in range(rng.randrange(1,7))]
        m=1<<max(k for a,b,k in rows)
        brute=any(all((sum(a*z for a,z in zip(row,u))-b)%(1<<k)==0 for row,b,k in rows)
                  for u in product(range(m),repeat=n))
        assert brute==feasible(rows),(rows,brute)
    print("Independent affine solver: 700 brute-force systems passed.",flush=True)
    for _ in range(350):
        n=rng.randrange(1,4); k=rng.randrange(1,4); modulus=1<<k
        u0=tuple(rng.randrange(modulus) for j in range(n))
        rows=[]
        for t in range(rng.randrange(1,5)):
            a=tuple(rng.randrange(-8,9) for j in range(n)); h=rng.randrange(1,k+1)
            rows.append((a,sum(a*z for a,z in zip(a,u0)),h))
        a=tuple(rng.randrange(-8,9) for j in range(n)); const=rng.randrange(-8,9)
        expected={(const+sum(b*z for b,z in zip(a,u)))%modulus for u in product(range(modulus),repeat=n)
                  if all((sum(b*z for b,z in zip(row,u))-rhs)%(1<<h)==0 for row,rhs,h in rows)}
        assert expected==coset_image(tuple(rows),a,const,k)
    print("Independent affine image: 350 brute-force systems passed.",flush=True)
    spf=v.sieve(2002)
    for x in range(1,2001):
        S=tuple(v.support(x+i,spf) for i in range(3))
        F=tuple(prod(v.sf(x+i,spf)) for i in range(3))
        assert first_failure(x,S,F,spf) is None,(x,S,F)
    print("2,000 realized triples retained.",flush=True)

def scan(lo,hi,spf=None,verbose=True):
    if spf is None:spf=v.sieve(hi+2)
    c=Counter();examples={}
    for x in range(lo,hi+1):
        c["starts"]+=1
        S=tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:continue
        base=[F for F in v.candidates(x,S,spf) if old.first_failure(S,F) is None]
        if not base:continue
        c["fixed_unresolved_starts"]+=1
        c["fixed_surviving_candidates"]+=len(base)
        survived=False
        for F in base:
            f=first_failure(x,S,F,spf)
            if f:
                kind,q=f
                c["excluded_"+kind]+=1
                examples.setdefault(kind,(x,S,F,q))
            else:
                survived=True;c["linked_surviving_candidates"]+=1
        c["linked_unresolved_starts" if survived else "new_unique_starts"]+=1
    assert c["fixed_unresolved_starts"]==c["linked_unresolved_starts"]+c["new_unique_starts"]
    assert c["fixed_surviving_candidates"]==sum(c[k] for k in ("linked_surviving_candidates","excluded_support_joint","excluded_linked_prime","excluded_new_prime"))
    if verbose:
        print("Range",lo,hi)
        for k in sorted(c):print(k,c[k])
        print("Examples",examples)
    return c

if __name__=="__main__":
    assert __debug__
    a=argparse.ArgumentParser()
    a.add_argument("--lo",type=int,default=1)
    a.add_argument("--hi",type=int,default=100000)
    a.add_argument("--selfcheck",action="store_true")
    args=a.parse_args()
    assert 1<=args.lo<=args.hi
    if args.selfcheck:selfcheck()
    scan(args.lo,args.hi)
