#!/usr/bin/env python3
"""Independent one-sided searches. All roots and order tests are exact."""
import sys
from pathlib import Path
from math import gcd, isqrt
from functools import lru_cache
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'stage99'))
from check99 import LIMIT, checked_factors, divisors, v2, power


@lru_cache(None)
def residues(k):
    # A necessary residue test. It needs no primality assumptions.
    m = 1
    for p in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
              67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
              131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191):
        if gcd(p-1, k) > 1 and m*p < 20000:
            m *= p
    return m, {pow(x, k, m) for x in range(m)}


def root(n, k):
    assert n > 1 and k > 0
    if k == 1:
        return n
    if k == 2:
        t = isqrt(n)
        return t if t*t == n else None
    m, ok = residues(k)
    if n%m not in ok:
        return None
    lo, hi = 1, 1<<((n.bit_length()+k-1)//k)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k >= n:
            hi = mid
        else:
            lo = mid
    return hi if hi**k == n else None


def exact_period(M, t, r):
    assert pow(2, t*r, M) == 1
    return all(pow(2, t*j, M) != 1 for j in range(1, r) if r%j == 0)


def left(table):
    counts = Counter()
    pending = set()
    hits = set()
    for v in range(2, LIMIT+1):
        for d in range(2, LIMIT//v+1):
            K = (1<<(v*d))-1
            for A in divisors(table[v*d]):
                if A <= d or v2(A+1) != v or not exact_period(A, v, d):
                    continue
                counts["seeds"] += 1
                W = A
                j = 1
                while K%W == 0:
                    # j=min(a,b), both odd. First take b=j.
                    counts["powers"] += 1
                    u = 2
                    while (1<<u)**(d-1) <= d**d*W:
                        counts["u"] += 1
                        B = root((W<<u)+1, d)
                        if B and B%4 == 1:
                            pending.add((A, B, j, d, u, v))
                        u += 1
                    # Now take a=j<b. T=B^c≤A^a.
                    T = (W+1)>>v
                    c = 1
                    while 5**c <= T and T%4 == 1:
                        if gcd(c, d) == 1:
                            B = root(T, c)
                            if B and B%4 == 1:
                                n = B**d-1
                                u = v2(n)
                                b = power(n>>u, A)
                                if b and j < b and b%2 and gcd(j, b) == 1:
                                    hits.add((A, B, j, b, c, d, u, v))
                        c += 1
                    W *= A*A
                    j += 2
    print("vd bounded, d>1:", dict(counts))
    print("Partial rows", len(pending), sorted(pending))
    return pending, hits


def right(table):
    counts = Counter()
    pending = set()
    hits = set()
    for u in range(2, LIMIT+1):
        for a in range(3, LIMIT//u+1, 2):
            K = (1<<(u*a))-1
            for B in divisors(table[u*a]):
                if B <= 2*a or B%4 != 1 or v2(B-1) > u or not exact_period(B, u, a):
                    continue
                counts["seeds"] += 1
                W = B
                j = 1
                while K%W == 0:
                    # j=min(c,d). First take c=j. A^(a-1)≤2*W.
                    counts["powers"] += 1
                    v = 2
                    while ((1<<v)-1)**(a-1) <= 2*W:
                        counts["v"] += 1
                        A = root((W<<v)-1, a)
                        if A and A%4 == 3:
                            pending.add((A, B, a, j, u, v))
                        v += 1
                    # Now take d=j<c. Z=A^b.
                    if v2(W-1) == u:
                        Z = (W-1)>>u
                        b = 1
                        while 3**b <= Z and Z%4 == 3:
                            if gcd(a, b) == 1:
                                A = root(Z, b)
                                if A and A%4 == 3:
                                    v = v2(A+1)
                                    c = power((A**a+1)>>v, B)
                                    if c and j < c and gcd(c, j) == 1:
                                        hits.add((A, B, a, b, c, j, u, v))
                            b += 2
                    W *= B
                    j += 1
    print("ua bounded, a>1:", dict(counts))
    print("Partial rows", len(pending), sorted(pending))
    return pending, hits


def run(table):
    p_left, h_left = left(table)
    for A, B, b, d, u, v in sorted(p_left):
        # No initial cap. Exact period equals a, and 2*a<B.
        a = next(j for j in range(1, B) if pow(2, u*j, B) == 1)
        if a < b or a%2 == 0 or gcd(a, b) != 1:
            continue
        c = power((A**a+1)>>v, B)
        if c and gcd(c, d) == 1:
            h_left.add((A, B, a, b, c, d, u, v))
    print("vd bounded, endpoint solutions:", sorted(h_left))
    assert h_left == {(39, 5, 1, 1, 1, 4, 4, 3)}
    assert gcd(2*39+1, 2*5**4-1) == 1
    p_right, h_right = right(table)
    for A, B, a, c, u, v in sorted(p_right):
        # No initial cap. Exact period equals d, and d<A.
        d = next(j for j in range(1, A) if pow(2, v*j, A) == 1)
        if d < c or gcd(c, d) != 1 or v2(B**d-1) != u:
            continue
        b = power((B**d-1)>>u, A)
        if b and b%2 == 1 and gcd(a, b) == 1:
            h_right.add((A, B, a, b, c, d, u, v))
    print("ua bounded, a>1, endpoint solutions:", sorted(h_right))
    assert not h_right
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep all certificate checks")
    run(checked_factors())
