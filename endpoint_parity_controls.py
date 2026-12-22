"""Independent mask enumeration, actual centers, and a simplex example."""
from collections import Counter
from itertools import product
from math import gcd, prod

from affine_endpoints import parameters
from cubic_ratio import primes
from cubic_residues import pairs
from endpoint_parity import classes, filtered_solutions, obstruction


def brute(P, B):
    # Compare both parity vectors directly using sets of squares.
    squares = {q: {i*i % q for i in range(1, q)} for q in P+B if q != 2}
    divisors = [1]
    for p in P:
        divisors += [d*p for d in divisors]
    out = set()
    for l, r in product(divisors, repeat=2):
        g = gcd(l, r)
        if g > 2 or l == r:
            continue
        if l*r % 2:
            if (r-l) % 8 != 2:
                continue
        elif 2 in B:
            continue
        if any(-l % q not in squares[q] or r % q not in squares[q]
               for q in B if q != 2):
            continue
        if any((l % p == 0 and 2*r % p not in squares[p]) or
               (r % p == 0 and -2*l % p not in squares[p])
               for p in P if p != 2):
            continue
        out.add(l*r//g**2)
    return out


def small():
    values = (2, 3, 5, 7, 11, 13, 17)
    count = 0
    for flags in product(range(3), repeat=len(values)):
        P, B = (tuple(p for p, f in zip(values, flags) if f == j) for j in (1, 2))
        expected = brute(P, B)
        assert set(classes(P, B)) == expected, (P, B)
        limited = list(classes(P, B, limit=2))
        assert set(limited) <= expected and len(set(limited)) == min(2, len(expected))
        count += 1
    print(count, "pool pairs matched direct enumeration")
    assert set(classes((2, 3, 5), (2,))) == set(classes((3, 5), (2,)))
    assert not list(filtered_solutions(1, 1))
    assert not list(filtered_solutions(1, 3))
    assert not obstruction(211, 1, mandatory=())
    try:
        obstruction(1, 3, mandatory=(5,))
    except ValueError:
        pass
    else:
        raise AssertionError("unjustified mandatory prime accepted")


def actual():
    counts = Counter()
    witnesses = {}
    for t in range(2, 100002):
        P = tuple(sorted(set(primes(t-1)) | set(primes(t+1))))
        B = tuple(primes(t))
        z, d = t*t-1, 1
        for p in P:
            while z % p == 0:
                z //= p
                d = d//p if d % p == 0 else d*p
        assert z == 1
        old = set(parameters(P, B))
        new = set(classes(P, B))
        assert d in new and new <= old, (t, P, B, d)
        counts[len(old) == 1, len(new) == 1] += 1
        if len(new) == 1 and len(old) > 1:
            witnesses.setdefault(t % 2, (t, P, B, d))
    print("100000 centers, (affine singleton, new singleton)", sorted(counts.items()))
    print("First strict examples", sorted(witnesses.values()))


def beyond_interval():
    for t, d in ((16000204, 256006528041615), (16000431, 16000862011610)):
        P = tuple(sorted(set(primes(t-1)) | set(primes(t+1))))
        B = tuple(primes(t))
        assert len(set(parameters(P, B))) == 16
        assert set(classes(P, B)) == {d}
        assert (t*t-1) == d*(1 if t % 2 == 0 else 16)
        print("Strict example", t, P, B, d)


def family():
    P = (1615151, 3786397, 6548653, 2191993, 2668093, 2349313, 1986601, 16607977)
    Q = (3, 7, 11, 19, 23)
    lines = ((), (1, 2, 3), (1, 4, 5), (2, 4, 6), (1, 6, 7))
    D = prod(P)
    assert tuple(primes(D)) == tuple(sorted(P))
    assert P[0] % 8 == 7
    for i, p in enumerate(P[1:], 1):
        assert p % 8 == (5 if i in (1, 2, 4) else 1)
        assert pow(P[0], (p-1)//2, p) == 1
    for q, line in zip(Q, lines):
        assert (P[1]**2-1) % (q*q)
        for i, p in enumerate(P):
            assert p % q == (q-1 if i == 0 or i in line else 1)
    assert len(set(parameters(P, (2,)+Q))) == 8
    assert set(classes(P, Q)) == {P[0]}
    a, b = (D+1)//2, (D-1)//2
    # Second ratio has v_29(V) = 1, and all q in Q divide U.
    assert D % 29
    h = prod(Q)
    v = 1 + D*((-1-pow(D, -1, h)) % h)
    v += D*h*((29-v)*pow(D*h, -1, 29**2) % 29**2)
    assert v % 29**2 == 29
    for u, v in ((a*a, b*b), (v+D, v)):
        assert u-v == D and gcd(u, v) == 1
        assert all(u*v % q == 0 for q in Q)
        assert obstruction(u, v, mandatory=Q)
        for modulus in (16, 27, 49, 121, 24*7*11, 19*23):
            assert (0, 0) in pairs(u, v, modulus)
    print("Simplex example: 8 affine classes, 1 remaining, both ratios excluded")


if __name__ == "__main__":
    assert __debug__
    small()
    family()
    beyond_interval()
    actual()
