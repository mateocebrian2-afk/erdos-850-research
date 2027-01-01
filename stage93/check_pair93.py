#!/usr/bin/env python3
"""Independent CRT check for the strict 16/3 slope in Pair93.lean."""
from math import gcd

C = 7_573_500


def modulus(a):
    if a in (2, 3, 5, 7, 11, 13):
        return a**21
    if a in (4, 9):
        return a**18
    return a**16


def check():
    assert 1025**16 > 2**160
    table = [modulus(i) for i in range(1025)]
    pairs = noncoprime = tested = 0
    for a in range(5, 1025):
        A = table[a]
        for b in range(2, a):
            pairs += 1
            if gcd(a, b) != 1:
                noncoprime += 1
                continue
            B = table[b]
            upper = C**2 * (a*b*(b-1))**6
            inv = pow(A, -1, B)
            for shift in (-2, -1, 1, 2):
                k = shift * inv % B
                assert k and (A*k-shift) % B == 0
                tested += 1
                if A*k <= upper:
                    raise ArithmeticError((a, b, shift, A*k))
    print(f"5 <= a <= 1024, 2 <= b < a. Pairs = {pairs}")
    print(f"Noncoprime = {noncoprime}, coprime = {pairs-noncoprime}")
    print(f"Signed congruences = {tested}, survivors = 0")

    # The pair (4,3) has third excess 1 and forces the stronger 2^37.
    A, B = 2**37, 3**21
    upper = C**2 * 12**6
    assert upper < A*B
    remaining = []
    for gap in (-2, -1, 1, 2):
        v = B * (gap * pow(B, -1, A) % A)
        if v <= upper:
            assert v % 3**23 == 0 and v % 3**24 != 0
            remaining.append((gap, v))
    assert remaining == [(2, 23687346207739346946)]
    print(f"(4,3) gives {remaining[0][1]} with 3-adic order 23, excluded.")
    print("PASS")


if __name__ == "__main__":
    check()
