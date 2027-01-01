#!/usr/bin/env python3
"""Independent exact check of the single-excess obstruction in Solo93.lean."""
from array import array
from math import isqrt, prod

C = 7_573_500
SLOTS = [(4, 2**7), (8, 2**10), (9, 3**7), (16, 2**13)]


def sieve(limit):
    """Smallest prime factor at each index, with zero used for primes."""
    spf = array("I", [0]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not spf[p]:
            for multiple in range(p*p, limit + 1, p):
                if not spf[multiple]:
                    spf[multiple] = p
    return spf


def support(n, spf):
    while n > 1:
        p = spf[n] or n
        yield p
        while n % p == 0:
            n //= p


def smooth(primes, limit):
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


def check(e, b, spf):
    # The lower and upper entries in the selected position are b*m, e*b^5*k.
    a = e*b**5
    m_min, m_max = (2**27 - 2) // b + 1, C*e**3 // b
    k_min, k_max = (2**54 - 2) // a + 1, C**2*e**6 // a
    pairs = 0
    for k in range(k_min, k_max + 1):
        y = a*k
        primes = tuple(support(k, spf))[::-1]
        r = prod(primes)
        for z in smooth(primes, m_max // r):
            m = r*z
            if m < m_min:
                continue
            x = b*m
            pairs += 1
            if e*(x+1)**5 % (y+1) == 0 or e*(x-1)**5 % (y-1) == 0:
                raise ArithmeticError(f"Possible neighbor at e={e}, b={b}, k={k}, m={m}")
    print(f"e={e}  b={b}  k={k_min}..{k_max}  m={m_min}..{m_max}  pairs={pairs}")
    return pairs


if __name__ == "__main__":
    spf = sieve(max(C**2*e**6 // (e*b**5) for e, b in SLOTS))
    count = sum(check(e, b, spf) for e, b in SLOTS)
    print(f"PASS  pairs={count}  neighbor tests={2*count}  survivors=0")
