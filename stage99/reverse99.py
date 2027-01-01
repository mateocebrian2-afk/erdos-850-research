#!/usr/bin/env python3
"""Second search from the left base. No orders or lifting in d."""
from math import gcd
from check99 import LIMIT, checked_factors, divisors


def exact_exponent(n, z):
    if n <= 1 or z <= 1:
        return None
    lo, hi = 1, n.bit_length()
    while lo < hi:
        mid = (lo+hi)//2
        if z**mid >= n:
            hi = mid
        else:
            lo = mid+1
    return lo if z**lo == n else None


def reverse(table, limit):
    found = set()
    rows = 0
    for v in range(2, limit+1):
        for d in range(1, limit//v+1):
            for A in divisors(table[v*d]):
                # a odd implies 2^v exactly divides A+1.
                if (A+1) % (2 << v) != 1 << v:
                    continue
                rows += 1
                for a in range(1, limit//2+1, 2):
                    T = (A**a + 1) // (1 << v)
                    if T == 1 or T % 4 != 1:
                        continue
                    for u in range(2, limit//a+1):
                        # If T=B^c and B | 2^(ua)-1, all its prime factors
                        # occur in the following gcd. Cancel them to check.
                        H = gcd(T, (1 << (u*a))-1)
                        if H <= 1:
                            continue
                        z = T
                        while (r := gcd(z, H)) > 1:
                            z //= r
                        if z != 1:
                            continue
                        for B in divisors(table[u*a]):
                            if B <= 1 or B % 4 != 1 or H % B or gcd(A,B) != 1:
                                continue
                            c = exact_exponent(T, B)
                            if c is None or gcd(c,d) != 1:
                                continue
                            n, rest = divmod(B**d-1, 1 << u)
                            if rest:
                                continue
                            b = exact_exponent(n, A)
                            if b and b%2 and gcd(a,b) == 1:
                                found.add((A,B,a,b,c,d,u,v))
    print("Reverse search from (v,d,A) rows:", rows)
    print("Endpoint equation survivors:", sorted(found))
    assert found == {(39,5,1,1,1,4,4,3)}
    assert gcd(2*39+1, 2*5**4-1) == 1
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    reverse(checked_factors(), LIMIT)
