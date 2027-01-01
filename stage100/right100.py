#!/usr/bin/env python3
"""Exclude rank five with a=1 and 2 <= u <= 128. Python 3.10+.

No bound on b, d or v. This is a finite modular certificate using only
necessary conditions from the endpoint equations and the center.
"""
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "stage99"))
from check99 import checked_factors, LIMIT, divisors, v2


def candidates(table):
    # B^c | 2^u-1. Since 2^u>B and v_2(B-1)<u, lifting gives even d.
    # Thus c is odd by gcd(c,d)=1. Enumerate every possible positive c.
    for u, factors in sorted(table.items()):
        exponents = Counter(factors)
        for c in range(1, max(exponents.values())+1, 2):
            roots = [p for p, n in exponents.items() for _ in range(n//c)]
            for B in divisors(roots):
                if B > 1 and B % 4 == 1:
                    e = u-v2(B-1)
                    assert e >= 2 and ((1 << u)-1) % (B**c) == 0
                    yield B, c, u, e


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n)+1))


def restrict(B, c, D, primes, progression, rejected=None):
    """Assume D|d. Intersect all tests with v = r mod m, 0 <= r < m."""
    r, m = progression
    for p in primes:
        if pow(B, D, p) != 1:
            continue
        # p | B^d-1 implies p | A and 2^v B^c = 1 mod p.
        # Along v = r + m*j the multiplier is t = 2^m mod p.
        # One full period gives either no hit or one class modulo its length.
        z, t = pow(2, r, p)*pow(B, c, p) % p, pow(2, m, p)
        y = z
        for j in range(p-1):
            if y == 1:
                r += m*j
                break
            y = y*t % p
            if y == z:
                if rejected is not None:
                    rejected.append(p)
                return None
        else:
            raise AssertionError("period exceeds p-1")
        w, length = t, 1
        while w != 1:
            w = w*t % p
            length += 1
        m *= length
        assert 0 <= r < m and pow(2, r, p)*pow(B, c, p) % p == 1
    return r, m


def search(table):
    fermat = (3, 5, 17, 257, 65537)
    assert all(map(prime, fermat))
    small = [p for p in range(3, 2001, 2) if prime(p)]
    count = Counter()
    for B, c, u, e in candidates(table):
        count["candidates"] += 1
        D = 1 << e
        first = restrict(B, c, D, fermat, (0, 1))
        if first is None:
            continue
        count["fermat"] += 1
        second = restrict(B, c, D, small, first)
        if second is None:
            continue
        count["small"] += 1

        # Since d is even and c odd, g is odd. If b=1, g divides u.
        # The largest odd divisor of u here is less than the proved g>=8.
        assert (u >> v2(u)) < 8
        # Otherwise odd b>=3. For each p below, p|A implies p^3|B^d-1.
        # As p^3 does not divide B^D-1, the quotient (B^d-1)/(B^D-1)
        # is divisible by p. This geometric sum is d/D modulo p.
        forced = [p for p in small if pow(B, D, p) == 1 and pow(B, D, p**3) != 1]
        enlarged = D*prod(forced)
        assert gcd(D, prod(forced)) == 1
        rejected = []
        third = restrict(B, c, enlarged, small, second, rejected)
        assert third is None and len(rejected) == 1, (B, c, u, e, third)
        print(f"  B={B} c={c} u={u} e={e} v={second[0]} mod {second[1]}"
              f" forced={forced} rejected at p={rejected[0]}")
        count["eliminated"] += 1
    print(f"a=1, u <= {LIMIT}, no other cutoff on the variables")
    print(f"  triples (B,c,u): {count['candidates']}")
    print(f"  after Fermat primes: {count['fermat']}")
    print(f"  after odd primes <= 2000: {count['small']}")
    print(f"  remaining: {count['small']-count['eliminated']}")
    assert count == Counter(candidates=75107, fermat=549, small=11, eliminated=11)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep all certificate checks")
    search(checked_factors())
    print("PASS")
