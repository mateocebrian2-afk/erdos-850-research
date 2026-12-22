"""Simultaneous endpoint residues at fixed reduced m^3/n."""
from math import gcd

from cubic_ratio import primes, solutions


def _check(u, v):
    if min(u, v) < 1 or gcd(u, v) != 1 or u == v:
        raise ValueError("expected a reduced positive ratio other than one")


def centers(pool, modulus):
    """Residues of possible centers, allowing all endpoint products."""
    if modulus < 2:
        raise ValueError("expected modulus >= 2")
    pool = tuple(pool)
    if any(gcd(p, modulus) != 1 for p in pool):
        raise ValueError("modulus must be coprime to all endpoint primes")
    units = {1}
    todo = [1]
    while todo:
        a = todo.pop()
        for p in pool:
            b = a*p % modulus
            if b not in units:
                units.add(b)
                todo.append(b)
    return {(a+1) % modulus for a in units if (a+2) % modulus in units}


def _pairs(u, v, modulus, pool):
    allowed = centers(pool, modulus)
    common = gcd(u*v, modulus)
    allowed = [t for t in allowed if t % common == 0]
    by_value = {}
    for n in allowed:
        by_value.setdefault(u*n % modulus, []).append(n)
    for m in allowed:
        for n in by_value.get(v*m**3 % modulus, ()):
            if gcd(m, modulus) == gcd(n, modulus):
                yield m, n


def pairs(u, v, modulus):
    """Local pairs for a squarefree modulus coprime to U-V."""
    _check(u, v)
    if any(modulus % (p*p) == 0 for p in primes(modulus)):
        raise ValueError("expected a squarefree modulus")
    return set(_pairs(u, v, modulus, tuple(primes(abs(u-v)))))


def obstruction(u, v, moduli=(7, 13, 19, 31, 37, 43, 55, 61, 67, 73, 79, 91, 97)):
    """First obstructing external squarefree modulus, or None."""
    _check(u, v)
    pool = tuple(primes(abs(u-v)))
    for q in moduli:
        if q < 2 or any(q % (p*p) == 0 for p in primes(q)):
            raise ValueError("expected a squarefree modulus >= 2")
        if gcd(q, u-v) == 1 and next(_pairs(u, v, q, pool), None) is None:
            return q
    return None


def filtered_solutions(u, v, **kwargs):
    if u == v:
        yield from solutions(u, v)
    elif obstruction(u, v, **kwargs) is None:
        yield from solutions(u, v)
