#!/usr/bin/env python3
"""Independent exact check of the additional finite tests at slope 21/4."""
from math import gcd, prod
from check91 import factors, smooth

C = 7_573_500

def crt_screen():
    assert 12149**3 * 2**5 > C**2
    modulus = [0] + [n**21*prod(factors(n))**5 for n in range(1, 12149)]
    single = []
    rows = pairs = 0
    for a in range(2, 12149):
        u = modulus[a]
        if u > C**2*a**18:
            continue
        rows += 1
        if u <= C**2*a**6 and 2**54 < C**2*a**6:
            single.append(a)
        for b in range(2, a):
            v = modulus[b]
            M = C**2*(a*b*(b-1))**6
            if gcd(a, b) != 1 or max(u, v) > M:
                continue
            pairs += 1
            assert gcd(u, v) == 1
            for A, B in ((u, v), (v, u)):
                for d in (1, 2):
                    t = B*((d*pow(B,-1,A)) % A)
                    assert t % A == d and t % B == 0 and M < t < A*B
    print(f"Admissible maxima {rows}, pairs {pairs}, CRT exclusions {4*pairs}")
    print(f"Single-position excesses {single}")
    assert single == [3, 4]
    assert pairs == 584

def last_screen():
    assert (C*4**3)**2 // 2**47 == 1669
    assert (C*4**3)//512 <= 946688
    checked = 0
    for k in range(128, 1670):
        for m in smooth(list(factors(k)), 946688):
            if m < 262144:
                continue
            checked += 1
            X, Y = 512*m, 2**47*k
            for sign in (-1, 1):
                assert (4*(X+sign)**5) % (Y+sign) != 0
    print(f"Last cofactor pairs {checked} (including even k), no neighbor works")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O")
    crt_screen()
    last_screen()
    print("PASS")

