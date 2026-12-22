"""Regression controls against PR 4 and explicit binary enumeration."""
from collections import Counter
from itertools import product
from random import Random
import affine_endpoints as a
import endpoint_pool as ep


def check():
    rng = Random(850)
    for _ in range(500):
        n = rng.randrange(9)
        rows = [(rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(12))]
        expected = {x for x in range(1<<n)
                    if all((x&m).bit_count()%2==b for m,b in rows)}
        sol = a.solve(rows,n)
        actual = set()
        if sol is not None:
            base,basis,rank = sol
            actual = {base}
            for z in basis:
                actual |= {x^z for x in actual}
            assert len(actual)==1<<(n-rank)
        assert actual==expected
    print("500 binary systems matched exhaustive enumeration")
    for P,tests in [
        (ep.P,[(),(2,),(3,),(2,3),(7,59,181,3583),(251,383,7703),(1861,1731659)]),
        ((2,11,41,47,59,97),[(),(3,),(3,5)]),
        ((2,7,29,31),[(3,5,13,23)]),((3,5,13,29),[(2,7,11,71)])]:
        ref = list(ep.enumerate_centers(P,Counter()))
        Q = tuple(q for q in (3,5,7,11,13,17,43) if q not in P)
        for B in tests:
            for exact in (False,True):
                wanted = sorted((T,d,k) for T,d,k in ref if all(T%q==0 for q in B)
                                and (not exact or ep.q.distinct_factors(T)==tuple(sorted(B))))
                for extra in [(),Q]:
                    got = sorted(a.generate(P,B,exact=exact,external=extra))
                    assert wanted==got,(P,B,exact,extra)
    print("48 filtered scans agree with unfiltered PR 4")
    P = (17239,48281,31721)
    Q = (5,13,17)
    assert all(all(p%j for j in range(2,int(p**0.5)+1)) for p in P)
    assert [[p%q for p in P] for q in Q]==[[4,1,1],[1,12,1],[1,1,16]]
    assert list(a.parameters(P,(),Q))==[]
    print("Forced-side example verified")


if __name__=='__main__':
    check()
