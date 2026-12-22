"""Inverse search at fixed reduced m^3/n, with m=x+1 and n=y+1."""
from math import gcd

from affine_endpoints import generate


def primes(z):
    """Trial division for modest positive inputs."""
    if z < 1:
        raise ValueError("positive input required")
    p = 2
    while p*p <= z:
        if z % p == 0:
            yield p
            while z % p == 0:
                z //= p
        p += 1 if p == 2 else 2
    if z > 1:
        yield z


def candidates(u, v):
    """Necessary endpoint pool and center conditions, before exact checks."""
    if min(u, v) < 1 or gcd(u, v) != 1:
        raise ValueError("expected a reduced positive ratio")
    if u == v:
        return  # The cubic case is impossible by the left endpoint.
    pool = tuple(primes(abs(u-v)))
    required = tuple(primes(u*v))
    for m, _, _ in generate(pool, required):
        n, remainder = divmod(v*m**3, u)
        if not remainder and n > m and all(n % p == 0 for p in required):
            yield m, n


def solutions(u, v):
    for m, n in candidates(u, v):
        if all(tuple(primes(m+i)) == tuple(primes(n+i)) for i in (-1, 0, 1)):
            yield m-1, n-1


def possible_primes(a, b):
    """Necessary local options for primes of V, not sufficient conditions."""
    if min(a, b) < 1 or gcd(a, b) != 1 or a == b:
        raise ValueError("expected a reduced positive ratio other than one")
    for p in primes(abs(a-b)):
        t = a-b
        e = 0
        while t % p == 0:
            e += 1
            t //= p
        if e % 2 == 0 and (p == 2 or pow(a*t, (p-1)//2, p) == 1):
            yield p
