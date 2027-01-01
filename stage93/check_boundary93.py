#!/usr/bin/env python3
"""Independent CRT and support check for the specified box at slope 16/3.

All arithmetic uses Python integers. The test deliberately allows both signs
at every position, even when only one neighbor belongs to the triple.
"""
from collections import Counter
from itertools import product
from math import gcd, prod

C = 7_573_500
LOWER = 2**54


def centers(es):
    """Centers Y = y+1 with Y = 1-i modulo es[i]^16, in the height range."""
    E = prod(es)
    modulus = E**16
    residue = 0
    for i, e in enumerate(es):
        q = e**16
        if q > 1:
            w = modulus // q
            residue += (1-i) * w * pow(w, -1, q)
    first = LOWER + (residue-LOWER) % modulus
    if any((first+i-1) % (e**16) for i, e in enumerate(es)):
        raise ArithmeticError(f"Incorrect CRT representative for {es}")
    return range(first, C**2*E**6, modulus)


def support(k):
    """Distinct prime divisors by exact trial division."""
    p = 2
    while p*p <= k:
        if k % p == 0:
            yield p
            while k % p == 0:
                k //= p
        p = 3 if p == 2 else p+2
    if k > 1:
        yield k


def smooth(primes, limit):
    """All positive integers up to limit with prime support in primes."""
    if not primes:
        if limit:
            yield 1
        return
    p, tail = primes[0], primes[1:]
    power = 1
    while power <= limit:
        for rest in smooth(tail, limit // power):
            yield power * rest
        power *= p


def check(es, Ys):
    E = prod(es)
    a = max(es)
    i = es.index(a)
    A, B = a**16, a**3
    lo, hi = 1 + (2**27 - 2) // B, C*E**3 // B
    pairs = 0
    for Y in Ys:
        T = Y+i-1
        k, rem = divmod(T, A)
        if rem or not k:
            raise ArithmeticError("Invalid upper cofactor")
        primes = tuple(support(k))[::-1]
        r = prod(primes)
        # Requiring one copy of each prime ensures identical support.
        for z in smooth(primes, hi // r):
            m = r*z
            if m < lo:
                continue
            U = B*m
            pairs += 1
            for sign in (-1, 1):
                if E*(U+sign)**5 % (T+sign) == 0:
                    raise ArithmeticError(f"Survivor {es=} {Y=} {i=} {k=} {m=} {sign=}")
    return pairs


def main():
    box = coprime = eligible = 0
    slots, heights, pairs = Counter(), Counter(), Counter()
    for es in product(range(1, 24), repeat=3):
        box += 1
        u, v, w = es
        if gcd(u, v) != 1 or gcd(u*v, w) != 1:
            continue
        coprime += 1
        E = prod(es)
        if E < 7:
            continue
        eligible += 1
        Ys = centers(es)
        if not Ys:
            continue
        key = tuple(sorted(es, reverse=True))
        slots[key] += 1
        heights[key] += len(Ys)
        pairs[key] += check(es, Ys)
    print("All ordered triples in [1,23]^3 =", box)
    print("Pairwise coprime triples =", coprime)
    print("Pairwise coprime triples with E >= 7 =", eligible)
    print("Triples with at least one center =", sum(slots.values()))
    print("Sorted triples with at least one center =", len(slots))
    print("  a   b   c      E   orders     centers       pairs")
    for key in sorted(slots, key=lambda t: (prod(t), t)):
        a, b, c = key
        print(f"{a:3} {b:3} {c:3} {prod(key):6} {slots[key]:8} {heights[key]:11} {pairs[key]:11}")
    total = sum(pairs.values())
    print(f"PASS  centers={sum(heights.values())}  pairs={total}  neighbor tests={2*total}  survivors=0")


if __name__ == "__main__":
    main()
