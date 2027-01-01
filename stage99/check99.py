#!/usr/bin/env python3
"""Finite rank-five search with two bounded cross-products. Python 3.10+."""
from collections import Counter
import json
from math import gcd, prod
from pathlib import Path

LIMIT = 128


def checked_factors():
    data = json.loads(Path(__file__).with_name("factors99.json").read_text())
    certified = {2}
    for p, (z, factors) in sorted((int(p), item) for p, item in data["primes"].items()):
        # Lucas primality criterion with a complete factorization of p-1.
        assert p > 2 and all(r in certified for r in factors) and prod(factors) == p-1
        assert pow(z, p-1, p) == 1
        assert all(gcd(pow(z, (p-1)//r, p)-1, p) == 1 for r in set(factors))
        certified.add(p)
    table = {int(n): fs for n, fs in data["factors"].items()}
    assert set(table) == set(range(2, LIMIT+1))
    for n, fs in table.items():
        assert prod(fs) == (1 << n)-1 and all(r in certified for r in fs)
    print(f"Checked {len(certified)-1} recursive prime certificates and {len(table)} products.")
    return table


def divisors(factors):
    values = [1]
    for p, e in Counter(factors).items():
        values = [z*p**j for z in values for j in range(e+1)]
    return values


def supported(x, y):
    while x != 1:
        z = gcd(x, y)
        if z == 1:
            return False
        x //= z
    return True


def v2(n):
    assert n > 0
    return (n & -n).bit_length()-1


def power(x, base):
    assert base > 1 and x > 0
    e = 0
    while x % base == 0:
        e += 1
        x //= base
    return e if x == 1 else None


def search(table, limit):
    # least[B] is the least positive n with B | 2^n-1.
    least = {}
    for n in range(2, limit+1):
        for B in divisors(table[n]):
            if B > 1 and B % 4 == 1:
                least.setdefault(B, n)
    counts = Counter(bases=len(least))
    hits, equations = [], set()
    for B, order in least.items():
        h = v2(B-1)
        for d in range(1, limit//2+1):
            # As B = 1 mod 4, splitting off factors of 2 in d gives this u.
            u = h+v2(d)
            step = order//gcd(order, u)
            if step % 2 == 0 or u*step > limit:
                continue
            counts["orders"] += 1
            L = pow(B, d)-1
            assert v2(L) == u
            W = L >> u                      # W = A^b
            if W <= 1 or W % 4 != 3:
                continue
            v = v2(W+1)                     # a and b are both odd
            if v*d > limit:
                continue
            counts["valuations"] += 1
            K = (1 << (v*d))-1
            H = gcd(W, K)
            if not supported(W, H):
                continue
            counts["supported"] += 1
            # A | H and H | K. Only survivors need trial of the divisors.
            for A in divisors(table[v*d]):
                if A % 4 != 3 or H % A or gcd(A, B) != 1:
                    continue
                b = power(W, A)
                if not b or b % 2 == 0:
                    continue
                counts["powers"] += 1
                for a in range(step, limit//u+1, 2*step):
                    if gcd(a, b) != 1 or a*d <= b:
                        continue
                    counts["tuples"] += 1
                    assert (pow(2, u*a, B) == 1 and W == A**b and v2(A**a+1) == v)
                    c = power((A**a+1) >> v, B)
                    if not c or gcd(c, d) != 1:
                        continue
                    assert A**a+1 == 2**v*B**c and B**d == 2**u*A**b+1 and b*c < a*d
                    counts["equations"] += 1
                    equations.add((A,B,a,b,c,d,u,v))
                    G = gcd(2*A**a+1, 2*B**d-1)
                    print("  equation survivor", (A, B, a, b, c, d, u, v), "centers", 2*A**a+1, 2*B**d-1, "gcd", G)
                    if supported(2*A**a+1, G) and supported(2*B**d-1, G):
                        hits.append((A, B, a, b, c, d, u, v))
    print(f"ua, vd <= {limit}. Counts are successive filters on different objects.")
    for label in ("bases","orders","valuations","supported","powers","tuples","equations"):
        print(f"  {label} {counts[label]}")
    print(f"  same center support {len(hits)}")
    assert equations == {(39,5,1,1,1,4,4,3)} and counts["equations"] == 1
    assert not hits


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep all certificate checks")
    search(checked_factors(), LIMIT)
    print("PASS")
