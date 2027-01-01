#!/usr/bin/env python3
"""Check a dyadic-ternary row with X | Y or X < 10**26. Python 3.10+, no -O.

See Smooth102.md. All arithmetic here uses integers. The auxiliary text file
contains proper divisors only. Each is verified at the point of use.
"""
from collections import Counter
from math import gcd, isqrt
from pathlib import Path


PRIMES = tuple(p for p in range(5, 5000, 2)
               if all(p % d for d in range(2, isqrt(p)+1)))


def quadratic_power(t, k, n):
    """The pair of coefficients of z^k modulo z² - t z + 1 and n."""
    a, b = 1, 0
    for bit in bin(k)[2:]:
        a, b = (a*a - b*b) % n, ((2*a + t*b)*b) % n
        if bit == "1":
            a, b = -b % n, (a + t*b) % n
    return a, b


def prime_certificate(X, sign):
    """For n=X+1 use an element of order X in the base ring.
    For n=X-1 use an element of order X in a quadratic algebra."""
    n = X+sign
    for t in range(2, 1024):
        if sign == 1:
            if pow(t, X, n) == 1 and all(
                    gcd(n, pow(t, X//r, n)-1) == 1 for r in (2, 3)):
                return
        elif (gcd(n, t*t-4) == 1 and quadratic_power(t, X, n) == (1, 0)
              and all(gcd(n, a-1, b) == 1 for a, b in
                      (quadratic_power(t, X//r, n) for r in (2, 3)))):
            return
    raise AssertionError(("missing primality witness", n))


def large_test(n, a, b, bound):
    """Return a divisor if the search for an eligible least prime finds one."""
    m = isqrt(n)
    v = b
    for i in range(a+1):
        if 2**i > bound:
            break
        while 2**i * 3**v > bound:
            v -= 1
        # The removed exponents are i and v, maximizing the latter.
        # If both choices of sign overlap, the set removes duplicates.
        A, B = 2**max(0, a-i-1), 3**(b-v)
        M = A*B
        u = A*pow(A, -1, B)
        roots = {1 % M, -1 % M, (1-2*u) % M, (2*u-1) % M}
        for z in roots:
            start = z if z >= 5 else z + ((5-z+M-1)//M)*M
            for p in range(start, m+1, M):
                if n % p == 0:
                    return p
    return None


def norm(u):
    return u[0]*u[0]+u[1]*u[1]


def add(v, k, u):
    return v[0]+k*u[0], v[1]+k*u[1]


def reduce_pair(u, v):
    """Unimodular reduction. Return a shortest nonzero vector first."""
    while True:
        if norm(u) > norm(v):
            u, v = v, u
        d, w = u[0]*v[0]+u[1]*v[1], norm(u)
        if 2*abs(d) <= w:
            return u, v
        v = add(v, -((2*d+w)//(2*w)), u)


def limit(P, Q, r, bound):
    """First k with no nonzero vector of squared length <= 2 bound²."""
    u, v = (1, 0), (0, 1)
    m = 1
    for k in range(1, 257):
        m *= r

        def image(z):
            return pow(P, 2*z[0], m)*pow(Q, 2*z[1], m) % m

        s, t = image(u), image(v)
        if s == t == 1:
            continue
        if s == 1:
            u, v, s, t = v, u, t, s
        assert s != 1 and pow(s, r, m) == 1
        j = next(i for i in range(r) if t*pow(s, i, m) % m == 1)
        u, v = reduce_pair((r*u[0], r*u[1]), add(v, j, u))
        if norm(u) > 2*bound*bound:
            return k
    raise AssertionError(("insufficient precision", P, Q, r))


def stripped(n, p):
    while n % p == 0:
        n //= p
    return n


def small_test(X, sign, h, bound, hits, counts):
    n = X + sign
    assert 1 < h < n and n % h == 0
    Q = stripped(n, h)
    if Q == 1:
        assert h in PRIMES
        counts["pure"] += 1
        return
    assert gcd(Q, h) == 1
    k = limit(h, Q, 2, bound)
    l = limit(h, Q, 3, bound)
    counts["lattices"] += 1
    counts["max2"] = max(counts["max2"], k)
    counts["max3"] = max(counts["max3"], l)
    # Under the two-prime hypothesis h and Q are powers of distinct primes.
    # No primality assumption on the supplied or discovered divisor h is needed.
    for c in range(1, k):
        Y = 2**c * 3
        for d in range(1, l):
            if Y > X and gcd(Y+sign, h) > 1 and gcd(Y+sign, Q) > 1:
                z = Y+sign
                while (g := gcd(z, n)) > 1:
                    z //= g
                if z == 1:
                    z = n
                    while (g := gcd(z, Y+sign)) > 1:
                        z //= g
                    if z == 1:
                        hits.append((X, Y, sign))
            Y *= 3


def check():
    witnesses = {int(n): int(p) for n, p in
                 (line.split() for line in Path(__file__).with_suffix(".txt")
                  .read_text().splitlines())}
    counts = Counter()
    hits = []
    for a in range(1, 221):
        for b in range(1, 221):
            X = 2**a * 3**b
            if X.bit_length() > 220:
                break
            bound = 10**15*X.bit_length()
            for sign in (-1, 1):
                counts["cases"] += 1
                n = X+sign
                h = next((p for p in PRIMES if n % p == 0), 0)
                if h == n:
                    counts["prime"] += 1
                    continue
                if X >= 10**26 and h and X//gcd(h*h-1, X) > bound:
                    counts["order"] += 1
                    continue
                if X >= 10**26:
                    factor = large_test(n, a, b, bound)
                    if factor:
                        counts["large_divisor"] += 1
                        small_test(X, sign, factor, bound, hits, counts)
                        continue
                    counts["large"] += 1
                    continue
                if not h:
                    h = witnesses.pop(n, 0)
                if h:
                    small_test(X, sign, h, bound, hits, counts)
                else:
                    prime_certificate(X, sign)
                    counts["prime"] += 1
    assert not witnesses
    print(dict(counts))
    print("candidate triples (X,Y,sign)", sorted(hits))
    assert not hits
    assert counts["cases"] == sum(counts[t] for t in
                                  ("prime", "pure", "large", "lattices", "order"))
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are enabled.")
    check()
