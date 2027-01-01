#!/usr/bin/env python3
"""Check an integer example with only forward support inclusion (Python 3.10+)."""
from math import gcd, isqrt, lcm, prod

X = 100165623
Y = 2247469982540063834910964983
P = (29, 13, 5)
Q = (3, 41, 7)
LOWER = [
    {3: 1, 29: 3, 37: 2},
    {2: 3, 13: 3, 41: 1, 139: 1},
    {5: 5, 7: 1, 19: 1, 241: 1},
]
UPPER = [
    {3: 6, 29: 1, 37: 1, 251: 1, 431: 1, 52751341: 1, 503479919: 1},
    {2: 3, 13: 1, 23: 1, 41: 6, 47: 1, 139: 1, 14887: 1, 2033807: 1},
    {5: 1, 7: 6, 19: 1, 59: 1, 241: 1, 1997: 1, 7081657776409: 1},
]


def prime(n):
    if n < 3 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def verify():
    assert 1 < X < Y and X % 2 == 1 and (Y-X) % 8 == 0
    delta = Y-X
    for start, rows in ((X, LOWER), (Y, UPPER)):
        assert sum(len(row) for row in rows) == len(set().union(*rows))
        for i, row in enumerate(rows):
            assert all(prime(p) and a > 0 for p, a in row.items())
            assert prod(p**a for p, a in row.items()) == start+i
    assert delta % prod(set().union(*LOWER)) == 0
    assert delta % prod(set().union(*UPPER)) != 0
    g = [gcd(X+i, Y+i) for i in range(3)]
    moduli = (g[1], lcm(g[0], g[2]), g[1])
    constants = (4, 4, 2)
    for i, (a, b) in enumerate(zip(LOWER, UPPER)):
        assert a.keys() < b.keys()
        assert a[P[i]] >= 3 and b[P[i]] == 1
        assert a[Q[i]] == 1 and b[Q[i]] >= 6
        m = moduli[i]
        assert delta % m == 0 and ((X+i)**2-1) % m == 0
        if i == 2:
            assert (X+i-1) % m == 0
        print("position", i, "gcd", g[i], "extra primes", sorted(b.keys()-a.keys()))
        for k in (1, 2, 8, 64):
            w = {p: (p**k).bit_length() for p in b}
            A = sum(w[p]*a[p] for p in a)
            B = sum(w[p]*b[p] for p in b)
            W = sum(w[p]*max(0, A*b[p] - B*a.get(p, 0)) for p in b)
            L = (m**k).bit_length()
            assert 0 < L*L <= constants[i]*W
            print(f"  k={k} L^2={L*L} C*W={constants[i]*W}")
    print("PASS. Forward inclusion holds, reverse inclusion fails in all three positions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    verify()
