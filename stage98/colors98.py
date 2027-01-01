#!/usr/bin/env python3
"""Independent executable checks of the one-color reconstruction in SyncEscape98.

Only the test oracle loops over lower starts. The actual solver enumerates
prime powers in one of three groups and uses direct modular inverses.
"""
from functools import lru_cache
from itertools import product
from math import gcd, prod


@lru_cache(maxsize=4096)
def primes_of(n):
    if n < 1:
        raise ValueError("positive entries required")
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        factors.append(n)
    return tuple(factors)


def normalized(y, F):
    if y <= 0 or F <= 0 or F % 2:
        raise ValueError("positive y and positive even F required")
    return tuple((F // g, b // g) for b in range(y, y + 3)
                 for g in (gcd(F, b),))


def solve_rows(y, F, c):
    """Return the unique v in [0, prod(c)) or None if the rows conflict.

    L_i and B_i are coprime, so a shared factor of L_i and c_i
    is impossible. A common divisor of c_i, c_j divides j-i, since
    gcd(F,y+i)*c_i divides y+i-F*v. A shared 2 at the endpoints
    would make both y-F*v and y+2-F*v multiples of 4, as F is even.
    Thus all inverses below must exist for compatible rows.
    """
    if len(c) != 3 or min(c) < 1:
        raise ValueError("three positive moduli required")
    C = prod(c)
    v = 0
    for (L, B), m in zip(normalized(y, F), c):
        if m == 1:
            continue
        other = C // m
        if gcd(L * other, m) != 1:
            return None
        v += other * (B * pow(L * other, -1, m) % m)
    return v % C


def reconstruct(y, F, c):
    v = solve_rows(y, F, c)
    if v is None or F * v >= y:
        return None
    return (y - F * v) % (F * prod(c))


def balanced_colors(y):
    primes = sorted(set().union(*(primes_of(y + i) for i in range(3))))
    return {p: k % 3 for k, p in enumerate(primes)}.__getitem__


def row_choices(b, B, color, j):
    """Enumerate exactly the selected smooth products below B.

    Larger products cannot divide a positive lower entry A < B.
    """
    choices = [1] if B > 1 else []
    for p in primes_of(b):
        if color(p) != j:
            continue
        old = choices
        choices = []
        for n in old:
            while n < B:
                choices.append(n)
                n *= p
    return choices


def color_solutions(y, F, color=None):
    """All lowerCheck98 witnesses, without enumerating the progression."""
    rows = normalized(y, F)
    if color is None:
        color = balanced_colors(y)
    if any(color(p) not in (0, 1, 2) for i in range(3) for p in primes_of(y + i)):
        raise ValueError("colors must be 0, 1, 2")
    found = set()
    for j in range(3):
        choices = [row_choices(y + i, B, color, j) for i, (_, B) in enumerate(rows)]
        for c in product(*choices):
            x = reconstruct(y, F, c)
            if x and x < y and (y - x) % F == 0 and all(
                    (y + i) % p == 0 for i in range(3) for p in primes_of(x + i)):
                found.add(x)
    return found


def _brute(y, F):
    # Test support inclusion without factoring either block.
    return {x for x in range(1, y) if (y - x) % F == 0 and all(
        pow(y + i, (x + i).bit_length(), x + i) == 0 for i in range(3))}


def _verify_witness(x, y, F, color):
    # Recover the *actual* selected factors of the normalized lower block.
    c = [[1, 1, 1] for _ in range(3)]
    for i in range(3):
        n = (x + i) // gcd(F, y + i)
        for p in primes_of(n):
            while n % p == 0:
                c[color(p)][i] *= p
                n //= p
    best = max(c, key=prod)
    C = prod(best)
    if not (x < F * C and solve_rows(y, F, best) == ((y - x) // F) % C
            and reconstruct(y, F, best) == x):
        raise AssertionError((x, y, F, best))


def test_colors():
    # Also test inconsistent systems, all-unit rows and shared factors at 2.
    systems = 0
    for F, y, c in product((2, 4, 6), range(1, 13), product(range(1, 5), repeat=3)):
        direct = solve_rows(y, F, c)
        expected = [v for v in range(prod(c)) if all(
            (y + i - F * v) % (gcd(F, y + i) * c[i]) == 0 for i in range(3))]
        if expected != ([] if direct is None else [direct]):
            raise AssertionError((F, y, c, direct, expected))
        systems += 1

    # Exercise all three nontrivial moduli together, with an empty color.
    if reconstruct(33, 2, (3, 2, 5)) != 3 or 3 not in color_solutions(33, 2, lambda p: 0):
        raise AssertionError("all three nontrivial moduli")

    print(f"CRT: {systems} small row systems verified")
    for F in (2, 4, 6):
        positives = even = active = 0
        for y in range(1, 501):
            expected = _brute(y, F)
            color = balanced_colors(y)
            got = color_solutions(y, F, color)
            if got != expected:
                raise AssertionError((F, y, got, expected))
            for x in expected:
                _verify_witness(x, y, F, color)
            positives += len(expected)
            if y % 2 == 0:
                even += len(expected)
                for x in expected:
                    active += any((x + i) // gcd(F, y + i) % 2 == 0 for i in (0, 2))
        if not (positives and even and active):
            raise AssertionError("missing positive repeated-prime tests")
        print(f"colors F={F}, 1<=y<=500: {positives} pairs verified, "
              f"{even} with even endpoints, {active} with residual 2")


if __name__ == "__main__":
    test_colors()
