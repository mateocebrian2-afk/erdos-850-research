"""Measure the benefit of support-exact residues against the same moduli
with arbitrary square factors, independently of increasing the moduli."""
import argparse
from collections import Counter
from functools import lru_cache
import support_residue_sieve as s
import verify_smaller as v

@lru_cache(maxsize=4096)
def factors(m):
    return tuple(v.distinct_factors(m))

@lru_cache(maxsize=100000)
def squares(f,m,required):
    q=factors(m)
    out=set()
    for a in range(m):
        r=f*a*a%m
        if all((r%p==0)==(p in required) for p in q):out.add(r)
    return frozenset(out)

def pass_squares(S,F,m):
    a,b,c=(squares(f%m,m,tuple(p for p in factors(m) if p in support)) for support,f in zip(S,F))
    return any((r+1)%m in b and (r+2)%m in c for r in a)

def run(hi):
    spf=v.sieve(hi+2)
    counts=Counter()
    for x in range(1,hi+1):
        S=tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:continue
        cand=list(v.candidates(x,S,spf))
        if not cand:continue
        counts['baseline_unresolved_starts']+=1
        any_sq=any_exact=False
        for F in cand:
            counts['baseline_candidates']+=1
            sq=all(pass_squares(S,F,m) for m in s.PRIMES+s.POWERS+s.JOINT)
            if sq:
                counts['square_candidates_surviving']+=1
                any_sq=True
            exact=s.first_failure(S,F) is None
            if exact:
                assert sq
                counts['exact_candidates_surviving']+=1
                any_exact=True
        counts['square_unresolved_starts']+=any_sq
        counts['exact_unresolved_starts']+=any_exact
    print('Range',1,hi)
    for k in sorted(counts):print(k,counts[k])
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--hi',type=int,default=100000)
    run(a.parse_args().hi)
