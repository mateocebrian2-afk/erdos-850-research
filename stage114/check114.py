#!/usr/bin/env python3
"""Independent arithmetic checks. No external packages or Lean inputs."""

from functools import cache
from itertools import combinations
from math import gcd


@cache
def factors(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            out.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        out.append((n, 1))
    return dict(out)


@cache
def orbit(m, primes):
    # All positive integers supported on primes, reduced modulo m.
    seen, todo = {1 % m}, [1 % m]
    while todo:
        n = todo.pop()
        for p in primes:
            a = n*p % m
            if a not in seen:
                seen.add(a)
                todo.append(a)
    return seen


def stripped(t, M, support):
    g = gcd(t, M)
    if not factors(g).keys() <= support:
        return False
    m = M // g
    generators = tuple(p for p in factors(g) if m % p)
    return (t // g) % m in orbit(m, generators)


def screens():
    total = nonunit = 0
    for M in range(1, 601):
        primes = tuple(factors(M))
        for size in range(len(primes)+1):
            for subset in combinations(primes, size):
                actual = orbit(M, subset)
                support = set(subset)
                for t in range(M):
                    assert stripped(t, M, support) == (t in actual), (M, subset, t)
                    total += 1
                    nonunit += gcd(t, M) > 1
    print(f"PASS supported residues, {total} cases including {nonunit} nonunits")


def sharp():
    # r parity constraints together with odd total parity.
    for r in range(1, 15):
        full = (1 << (r+1))-1
        witnesses = set()
        for e in range(1 << r):
            violations = e | (((e.bit_count()+1) % 2) << r)
            assert violations
            if violations.bit_count() == 1:
                witnesses.add(full ^ violations)
        assert len(witnesses) == r+1
    print("PASS sharpness in sign groups for 1 to 14 exponents")


def progression():
    indices = []
    for j in range(1000):
        p = 931+960*j
        u = 135237525+139450080*j
        m = 33809381+34862520*j
        assert u-1 == 4*m and 2*u+1 == 7**4*11**2*p
        assert u % 15 == 0 and u % 32 == 21 and p % 60 == 31
        assert gcd(m, 2*3*5*7*11) == 1
        if factors(p) == {p: 1} and max(factors(m).values()) == 1:
            indices.append(j)
    assert indices[0] == 2
    print(f"PASS progression, {len(indices)} admissible indices below 1000, first {indices[:6]}")


def sharp_arithmetic():
    from math import prod
    u, D, E = 4046325, 4046324, 8092651
    M = u*D*E
    x = 55763258743130518350-1
    y = x+u*x*(x+1)*(x+2)
    T = [(y+i)//(x+i) for i in range(3)]
    powers = {p**e for p, e in factors(M).items()}
    assert powers == {4, 3, 25, 53951, 47, 21523, 7, 71, 19, 857}
    assert [gcd(t, M) for t in T] == [7*71, D, 19*857]
    assert all(((x+i) % p == 0) == ((y+i) % p == 0)
               for i in range(3) for p in factors(M))
    phi = lambda n: prod(p**(e-1)*(p-1) for p, e in factors(n).items())
    assert pow(D, phi(u*E), M) == T[1] % M
    table = {3: (1, 2, 1, 2), 25: (4, 5, 5, 2), 53951: (372, 241, 131, 384),
             47: (2, 1, 7, 1), 21523: (99, 244, 273, 6), 7: (1, 2, 1, 1),
             71: (1, 2, 7, 1), 19: (5, 6, 1, 1), 857: (4, 41, 1, 1)}
    for s, t in combinations(sorted(powers), 2):
        m = s*t
        if 4 in (s, t):
            i, j, k, l = table[m//4]
        else:
            i = j = phi(M//(4*7*71))
            k = l = phi(M//(4*19*857))
        assert pow(7, i, m)*pow(71, j, m) % m == T[0] % m
        assert pow(19, k, m)*pow(857, l, m) % m == T[2] % m
    assert T[0] % 300 not in orbit(300, (7, 71))
    print("PASS 45 pairs across the 10 prime powers of uDE for u=4046325, failure at 3,4,25")


def mixed():
    u, D, E = 330165, 330164, 660331
    assert u == 9*5*11*23*29 and D == 4*59*1399 and E == 7*17*179*31
    table = {9: (3, 2, 2, 3), 5: (1, 3, 2, 1), 11: (3, 1, 1, 2),
             23: (7, 3, 4, 3), 29: (7, 4, 1, 6)}
    assert set(table) == {p**e for p, e in factors(u).items()}
    for s, (i, j, k, l) in table.items():
        for n in (7**i*17**j, 179**k*31**l):
            assert n % s == 1 and n % 4 == 3
    assert 31 not in orbit(60, (7, 17))
    assert 31 not in orbit(60, (7, 17, 179))
    assert all(not {7, 11} <= orbit(15, (r,)) for r in range(15))
    print("PASS five prime powers, joint test modulo 60 and noncyclicity modulo 15")

    # Directly adjust the exponent at each new precision.
    b = pow(D, 21360, E**2)
    assert b == 132411553114 and b % E == 1
    slope = (2+u)*((b-1)//E) % E
    assert gcd(slope, E) == 1
    modulus, k = E, 1
    for h in range(1, 65):
        t = pow(D, 21360*k, E*modulus)
        assert pow(D, 21360*k, u) == 1 and t % E == 1
        error, rem = divmod(t*t+u*(t+1), modulus)
        assert rem == 0
        digit = (-error*pow(slope, -1, E)) % E
        k += (modulus//E)*digit
        modulus *= E
    print("PASS reverse lifts at every prime of 660331 through depth 64")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without optimization")
    screens()
    sharp()
    progression()
    mixed()
    sharp_arithmetic()
