"""Finite exact-arithmetic sanity checks for PELL_SQUARECLASS_THEOREM.md."""
from math import gcd

def sequence(w, limit):
    t = [1, w]
    for _ in range(2, limit + 1):
        t.append(2*w*t[-1] - t[-2])
    return t

def factors(x):
    p = 2
    while p*p <= x:
        if x % p == 0:
            yield p
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        yield x

def valuation(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

def strip_shared_primes(n, m):
    """Remove all prime powers of n whose primes also divide m."""
    while (d := gcd(n, m)) > 1:
        n //= d
    return n

pairs = vals = 0
for w in range(2, 101):
    t = sequence(w, 101)
    for r in range(1, 50):
        for s in range(r+1, 51):
            d = gcd(r, s)
            g = gcd(t[r], t[s])
            assert g in (1, t[d]), (w, r, s)
            assert strip_shared_primes(t[s], g) > 1, (w, r, s)
            if (s//d) % 2 == 0:
                assert gcd(t[s], t[d]) == 1
            pairs += 1
    for p in factors(w):
        for k in range(1, 102, 2):
            assert valuation(t[k], p) == valuation(w, p) + valuation(k, p)
            vals += 1
print(f'Integer Chebyshev bases 2..100; 1 <= r < s <= 50: {pairs:,} pairs passed.')
print(f'Odd indices k <= 101, primes dividing each base: {vals:,} valuation checks passed.')
print('No counterexample in these finite tests (illustration, not proof).')
