"""Fixed-support residue sieve for Erdős #850.
Uses Mateo's verify_smaller.py as the baseline parity candidate generator.
No upper bound on a hypothetical partner is used.
"""
from functools import lru_cache
from collections import Counter
from itertools import product
from math import gcd, prod
import argparse
import verify_smaller as v

# Nested filters: primes, prime powers, composite moduli.
PRIMES = (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
POWERS = (32,64,128,9,25,27,49,81,125)
JOINT = (120,168,240,360,420,840,1155,1260)

@lru_cache(maxsize=16384)
def prime_residues(p, parity, m):
    """All p^e mod m for e>=1, e≡parity mod 2."""
    a=pow(p,1 if parity else 2,m)
    step=p*p%m
    seen=set()
    while a not in seen:
        seen.add(a)
        a=a*step%m
    return tuple(sorted(seen))

@lru_cache(maxsize=100000)
def coordinate_residues(s, mask, m):
    """Exact residues of positive integers with support s and exponent parity mask."""
    out={1%m}
    for j,p in enumerate(s):
        powers=prime_residues(p%m,(mask>>j)&1,m)
        out={a*b%m for a in out for b in powers}
    return frozenset(out)

def masks(S,F):
    return tuple(sum((f%p==0)<<j for j,p in enumerate(s)) for s,f in zip(S,F))

def possible(S, bits, m):
    a,b,c=(coordinate_residues(s,t,m) for s,t in zip(S,bits))
    return any((r+1)%m in b and (r+2)%m in c for r in a)

def first_failure(S,F):
    bits=masks(S,F)
    for group,mods in (('prime',PRIMES),('power',POWERS),('joint',JOINT)):
        for m in mods:
            if not possible(S,bits,m):
                return group,m
    return None

def selfcheck():
    # Independently enumerate small parity-constrained powers, with exponents
    # large enough to traverse any orbit of length at most m.
    for m in range(2,26):
        for p in (2,3,5,7,11):
            for b in (0,1):
                expected={pow(p,e,m) for e in range(1,2*m+3) if e%2==b}
                assert expected==set(prime_residues(p%m,b,m))
        for s in ((),(2,),(3,5),(2,3,7)):
            for mask in range(1<<len(s)):
                vals=[{pow(p,e,m) for e in range(1,2*m+3) if e%2==((mask>>j)&1)} for j,p in enumerate(s)]
                expected={prod(row)%m for row in product(*vals)}
                assert expected==coordinate_residues(s,mask,m)
    # Every actual positive start must survive all modular filters even where
    # its supports have one prime or share the prime 2.
    spf=v.sieve(2002)
    for x in range(1,2001):
        S=tuple(v.support(x+i,spf) for i in range(3))
        F=tuple(prod(v.sf(x+i,spf)) for i in range(3))
        assert first_failure(S,F) is None,(x,S,F)
    print('Self-checks: exhaustive small modular sets and 2000 realized starts passed.',flush=True)

def run(lo,hi,pell=False,spf=None,verbose=True):
    if spf is None: spf=v.sieve(hi+2)
    counts=Counter()
    examples=[]
    for x in range(lo,hi+1):
        S=tuple(v.support(x+i,spf) for i in range(3))
        counts['starts']+=1
        if min(map(len,S))<2:
            counts['single_support']+=1
            continue
        base=list(v.candidates(x,S,spf))
        counts['baseline_candidates']+=len(base)
        if not base:
            counts['baseline_local_unique']+=1
            continue
        counts['baseline_local_unresolved']+=1
        survivors=[]
        for F in base:
            failure=first_failure(S,F)
            if failure:
                group,m=failure
                counts['candidate_excluded_'+group]+=1
                counts['modulus_'+str(m)]+=1
            else:
                counts['candidate_survives']+=1
                survivors.append(F)
        if not survivors:
            counts['new_local_unique']+=1
            if len(examples)<10:
                examples.append((x,S,len(base),[(F,first_failure(S,F)) for F in base]))
        else:
            counts['new_local_unresolved']+=1
            if pell:
                unresolved=False
                for F in survivors:
                    for limit in (1500,12000,100000,500000):
                        t=v.eliminate(S,F,limit)
                        if t!='budget':break
                    counts['pell_'+t]+=1
                    if t=='budget':
                        unresolved=True
                        print('UNRESOLVED',x,S,F,flush=True)
                counts['final_unresolved' if unresolved else 'pell_unique']+=1
        if verbose and x%10000==0:print('Progress',x,flush=True)
    assert counts['starts']==hi-lo+1
    assert counts['starts']==sum(counts[k] for k in ('single_support','baseline_local_unique','new_local_unique','new_local_unresolved'))
    assert counts['baseline_candidates']==sum(counts[k] for k in ('candidate_excluded_prime','candidate_excluded_power','candidate_excluded_joint','candidate_survives'))
    if pell:
        assert counts['new_local_unresolved']==counts['pell_unique']+counts['final_unresolved']
    if verbose:
        print('Range',lo,hi)
        for key in sorted(counts):print(key,counts[key])
        print('New modular uniqueness examples:')
        for row in examples:print(row)
        if pell:
            print('Complete interval verified:',counts['final_unresolved']==0)
        print('End.',flush=True)
    return counts

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--lo',type=int,default=1)
    a.add_argument('--hi',type=int,default=100000)
    a.add_argument('--pell',action='store_true')
    a.add_argument('--selfcheck',action='store_true')
    args=a.parse_args()
    assert 1<=args.lo<=args.hi
    if args.selfcheck:selfcheck()
    run(args.lo,args.hi,args.pell)
