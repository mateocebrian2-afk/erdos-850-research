#!/usr/bin/env python3
"""Independent exact check at E = 5 using a smallest-prime-factor sieve."""
from array import array
from math import isqrt, prod

C = 7_573_500
B, A = 5**3, 5**16
M = C*5**3
KMIN = (2**54 - 2)//A + 1
KMAX = M*M//A
MMIN = (2**27 - 2)//B + 1
MMAX = M//B


def spf(limit):
    """Smallest prime divisor for composites, 0 for primes."""
    sieve = array('H', [0]) * (limit+1)
    for p in range(2, isqrt(limit)+1):
        if not sieve[p]:
            for n in range(p*p, limit+1, p):
                if not sieve[n]:
                    sieve[n] = p
    return sieve


def support(n, sieve):
    while n > 1:
        p = sieve[n] or n
        yield p
        while n % p == 0:
            n //= p


def check():
    sieve = spf(KMAX)
    pairs = 0
    for k in range(KMIN, KMAX+1):
        primes = tuple(support(k, sieve))
        # Start at the radical, allow all exponents of all its primes.
        values = [prod(primes)]
        for p in primes:
            # Iterating over an expanding list includes higher powers.
            for m in values:
                if m*p <= MMAX:
                    values.append(m*p)
        v = A*k
        for m in values:
            if MMIN <= m <= MMAX:
                pairs += 1
                u = B*m
                if 5*(u+1)**5 % (v+1) == 0 or 5*(u-1)**5 % (v-1) == 0:
                    raise ArithmeticError(f"Possible neighbor at {k=}, {m=}")
    print(f"E=5   {KMIN} <= k <= {KMAX}   {MMIN} <= m <= {MMAX}")
    print(f"PASS  upper cofactors={KMAX-KMIN+1}  pairs={pairs}  neighbor tests={2*pairs}  survivors=0")


if __name__ == '__main__':
    check()
