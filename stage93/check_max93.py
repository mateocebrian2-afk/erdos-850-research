#!/usr/bin/env python3
"""Independent CRT check for Max93.lean at or below the 16/3 slope."""
from math import gcd


def check():
    C = 7_573_500
    assert 1024**16 == 2**160
    assert 23**10 <= C**2 < 24**10
    assert 17 * 16 * 15 == 4080
    pairs = noncoprime = tested = 0
    for a in range(18, 1025):
        A = a**16
        for b in range(2, a):
            pairs += 1
            if gcd(a, b) != 1:
                noncoprime += 1
                continue
            B = b**16
            upper = C**2 * (a*b*(b-1))**6
            inv = pow(A, -1, B)
            for shift in (-2, -1, 1, 2):
                k = shift * inv % B
                assert k and (A*k-shift) % B == 0
                tested += 1
                if A*k <= upper:
                    raise ArithmeticError((a, b, shift, A*k))
    print(f"18 <= a <= 1024, 2 <= b < a. Pairs = {pairs}")
    print(f"Noncoprime = {noncoprime}, coprime = {pairs-noncoprime}")
    print(f"Signed congruences = {tested}, survivors = 0")
    print("Single excess <= 23. Two or more nontrivial excesses imply a <= 17.")
    print("PASS")


if __name__ == "__main__":
    check()
