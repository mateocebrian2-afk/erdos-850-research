"""Checks of the analytic classification in THREE_ENDPOINT_PRIMES.md."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from cubic_ratio import primes
from shared_residues import witness
from unit_growth import unit_pairs

EXPECTED = [(5, 17), (11, 161), (13, 55), (13, 97), (19, 49), (23, 485), (55, 97)]


def support(n):
    return tuple(primes(n))


def control(n=1000000):
    rad = [1]*(n+2)
    for p in range(2, n+2):
        if rad[p] == 1:
            for j in range(p, n+2, p):
                rad[j] *= p
    pools = defaultdict(list)
    for m in range(3, n+1, 2):
        L, R = rad[m-1], rad[m+1]
        if len(support(L)) + len(support(R)) <= 4:
            pools[L,R].append(m)
    got = sorted(pair for group in pools.values() for pair in combinations(group,2))
    assert got == EXPECTED
    for m, n in got:
        assert all(support(m+i)==support(n+i) for i in (-1,1))
        assert support(m)!=support(n)
        print("centers",m,n,"endpoint radicals",rad[m-1],rad[m+1],"middle",rad[m],rad[n])
    print("Even starts with centers through",len(rad)-2,"pair count",len(got))


def ratios():
    counts = Counter()
    for u in range(1,151):
        for v in range(1,151):
            if u==v or gcd(u,v)>1 or not list(unit_pairs(u,v,cap=200000)):
                continue
            P = support(abs(u-v))
            counts[len(P)] += 1
            if witness(P, support(u*v)):
                counts['shared'] += 1
    assert counts == {2:400,3:463,'shared':27}
    print("Cubic survivors by pool size",counts[2],counts[3],"also passing shared",counts['shared'])
    for p in (1000003, 1000033, 1000037):
        assert support(p)==(p,) and (3,2) in set(unit_pairs(1+18*p,1,cap=200000))
    print("Large-pool-radical controls retained the growth pair (3,2)")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    control()
    ratios()
