#!/usr/bin/env python3
"""Exhaustive necessary-center search, odd m <= 10**9, b=1, a>=2.
No probabilistic prime testing or nonstandard dependencies.
"""
from functools import lru_cache
from itertools import combinations
from math import prod

M = 10**9

@lru_cache(None)
def prime_factors(n):
    original = n
    out = []
    p = 3
    assert n % 2 == 1
    while p*p <= n:
        if n % p == 0:
            exponent = 0
            while n % p == 0:
                n //= p
                exponent += 1
            out.append((p, exponent))
        p += 2
    if n > 1:
        out.append((n, 1))
    # Trial division above proves primality of each extracted factor and
    # final remainder; check the original integer exactly.
    assert prod(p**e for p, e in out) == original
    return tuple(p for p, _ in out)

def centers(a, v, E, y_limit, filter_k=False):
    L = 2**E-1
    totals = [0, 0, 0]
    hits = []
    for s, t in combinations(prime_factors(L), 2):
        S = s*t
        if filter_k and 8*(L//S) >= M:
            continue
        totals[0] += 1
        sy = s
        while sy*t <= y_limit:
            y = sy*t
            while y <= y_limit:
                totals[1] += 1
                if y % 8 == 1:
                    r = (y+1)//2
                    if r >= 61:
                        totals[2] += 1
                        x = 2**(v+1)*r**a-1
                        z = x
                        i = j = 0
                        while z % s == 0:
                            z //= s
                            i += 1
                        while z % t == 0:
                            z //= t
                            j += 1
                        if z == 1 and i and j:
                            hits.append((a, v, r, s, t, x, y))
                y *= t
            sy *= s
    return totals, hits

def add(acc, row):
    acc[:] = [x+y for x, y in zip(acc, row)]

def check_a2():
    totals = [0,0,0]
    upper = 1+M*M//4+M
    y_limit = 9*M*M//4+1
    E = 1
    hits = []
    while 2**E < upper:
        row, positive = centers(2, E+1, E, y_limit, True)
        add(totals, row)
        hits.extend(positive)
        E += 1
    assert E == 58
    print("a2", "max E", E-1, "pairs, y, filtered", totals,
          "hits", len(hits), flush=True)
    assert totals == [198,19595,6971] and not hits, hits

def check_a3plus():
    totals = [0,0,0]
    hits = []
    a = 3
    while 32*61**(a-2) < M*2**(a-2):
        E = 1
        while 2**E < 1+M//8:
            for v in (a-1+E,a-1-E):
                if v >= 2:
                    row, positive = centers(a,v,E,M//8)
                    add(totals,row)
                    hits.extend(positive)
            E += 1
        assert E == 27 and a-3 < E
        a += 1
    assert a == 8
    print("a3plus", "max a", a-1, "max E", E-1,
          "pairs, y, filtered", totals, "hits", len(hits), flush=True)
    assert totals == [376,10990,3449] and not hits, hits

if __name__ == "__main__":
    check_a2()
    check_a3plus()
    assert pow(2,364,1093) == 1
    assert all(pow(2,k,1093) != 1 for k in (182,52,28))
    assert 3511 % 8 == 7
    print("Verified: no necessary-center hits for a>=2, b=1, odd m<=10^9.")
