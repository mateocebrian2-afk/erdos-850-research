#!/usr/bin/env python3
"""Independent integer checks for stage 91. The Lean proofs do not use this script."""
from math import gcd, isqrt, prod

C = 15_147_000

def factors(k):
    for p in range(2, isqrt(k) + 1):
        if k % p == 0:
            yield p
            while k % p == 0:
                k //= p
    if k > 1:
        yield k

def smooth(ps, limit):
    if not ps:
        yield 1
        return
    p, rest = ps[0], ps[1:]
    m = 1
    while m <= limit:
        for n in smooth(rest, limit // m):
            yield m * n
        m *= p

def pairs():
    possible = []
    tests = 0
    for a in range(2, 63):
        for b in range(2, 63):
            if gcd(a, b) != 1:
                continue
            A, B = a**26, b**26
            limit = C**2 * (a*b*(min(a,b)-1))**6
            for d in (1, 2):
                tests += 1
                r = B * ((d * pow(B, -1, A)) % A)
                assert 0 < r < A*B and r % A == d and r % B == 0
                if r <= limit:
                    possible.append((a, b, d, r))
    assert possible == [(3, 2, 2, 7901862714404765696)]
    center = possible[0][-1]-1
    primes = (5, 21661, 48731)
    assert all(list(factors(p)) == [p] and center % p == 0 for p in primes)
    assert prod(primes)**2 > center
    print(f"CRT checks {tests}, survivors {possible}")
    print(f"Center forced divisor {prod(primes)}, integer square root {isqrt(center)}")

def screen(e, bound):
    count = 0
    for k in range(1, bound + 1):
        for m in smooth(list(factors(k)), 946688):
            count += 1
            X, Y = e**5*m, e**26*k
            for t in (1, -1):
                assert (e*(X+t)**5) % (Y+t)
    print(f"E={e}, tested {count} cofactor pairs, neither neighbor works")
    return count

def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O")
    assert 62**8 < C**2 < 63**8
    assert {e for e in range(1, 63) if 2**54 < C**2*e**6 and e**26 <= C**2*e**6} == {3,4,5}
    assert C*27 < 4*2**27
    assert all((8*(-748)*k**3-16) % 9 and (8*1020*k**3+2) % 9 for k in range(9))
    pairs()
    assert screen(4, 208) == 18236
    assert screen(5, 2) == 21
    print("PASS")

if __name__ == "__main__":
    main()
