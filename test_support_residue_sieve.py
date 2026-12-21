"""Regression tests for the new sieve and its two worked examples."""
from itertools import product
from random import Random
from math import prod
import support_residue_sieve as s
import verify_smaller as v

def oracle(S,mask,m):
    # The e=e0+2k orbit enters a cycle by at most m transitions;
    # explicitly evaluating the first m+1 terms covers it.
    vals=[{pow(p,(1 if (mask>>j)&1 else 2)+2*k,m) for k in range(m+1)}
          for j,p in enumerate(S)]
    out={1%m}
    for terms in vals:
        out={a*b%m for a in out for b in terms}
    return out

def main():
    s.selfcheck()
    rng=Random(850)
    primes=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
    for _ in range(500):
        S=tuple(sorted(rng.sample(primes,rng.randrange(5))))
        mask=rng.randrange(1<<len(S))
        m=rng.randrange(2,181)
        assert oracle(S,mask,m)==s.coordinate_residues(S,mask,m)
    print('Independent explicit-power oracle: 500 random residue systems passed.')

    x=774
    S=((2,3,43),(5,31),(2,97))
    F=(6,1,194)
    assert list(v.candidates(x,S,v.sieve(x+2)))==[F]
    assert [sorted(s.coordinate_residues(t,r,13)) for t,r in zip(S,s.masks(S,F))]==[
        [2,5,6,7,8,11],[1,12],[1,3,4,9,10,12]]
    assert s.first_failure(S,F)==('prime',13)

    S=((2,5,13),(3,347),(2,521));F=(5,1,1042)
    assert F in list(v.candidates(1040,S,v.sieve(1042)))
    bits=s.masks(S,F)
    assert all(s.possible(S,bits,m) for m in (8,9,5))
    assert not s.possible(S,bits,360)
    print('Worked examples x=774 and x=1040 passed.')

    # Check that the original, unmodified verifier independently closes a
    # subinterval of the extension without the new sieve.
    v.spf=v.sieve(10005002)
    lo,hi,counts,left=v.scan((10000001,10005000))
    assert (lo,hi)==(10000001,10005000)
    assert not left and counts['open']==0
    print('Unmodified upstream verifier',lo,hi,sorted(counts.items()))
    print('All checks passed.')

if __name__=='__main__':main()
