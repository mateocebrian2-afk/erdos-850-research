"""Refine ordered mask compatibility using small residue rings."""
from functools import lru_cache
from math import gcd, prod

from cubic_ratio import primes
from inverse_supports import pool
from shared_endpoints import states, compatible

MODULI = (16, 9, 5, 7, 13, 17, 25, 31, 37, 41, 61, 73, 97)


@lru_cache(maxsize=65536)
def _multiples(q, g, values):
    out = 0
    while values:
        low = values & -values
        out |= 1 << (g * (low.bit_length()-1) % q)
        values ^= low
    return out


@lru_cache(maxsize=65536)
def _squares(q, generators):
    # Multiplicative monoid, including the empty product and nonunits.
    if not generators:
        return 2  # singleton {1} in a residue bitset
    g, *tail = generators
    values = _squares(q, tuple(tail))
    frontier = values
    while frontier:
        frontier = _multiples(q, g, frontier) & ~values
        values |= frontier
    return values


def _side(P, allowed, forced, parity):
    factors = []
    base = 1
    while allowed:
        bit = allowed & -allowed
        p = P[bit.bit_length()-1]
        factors.append(p)
        if parity & bit:
            base *= p
        elif forced & bit:
            base *= p*p
        allowed ^= bit
    return base, factors


def _values(q, side):
    base, factors = side
    gs = tuple(sorted({p*p % q for p in factors}))
    return _multiples(q, base % q, _squares(q, gs))


def _centers(q, left, right):
    a, b = _values(q, left), _values(q, right)
    return (((a << 1) & ((1 << q)-1)) | (a >> (q-1))) & ((b >> 1) | ((b & 1) << (q-1)))


def passes(P, mandatory_product, s, t, moduli=MODULI):
    """P is sorted and reduced. s,t must be states for that very P."""
    if not compatible(s, t):
        return False
    a, b = s.allow_left & t.allow_left, s.allow_right & t.allow_right
    two = int(P[0] == 2) & a & b
    left, right = s.left | t.left | two, s.right | t.right | two
    options = [(_side(P, a, left, w.left), _side(P, b, right, w.right))
               for w in (s, t)]
    for q in moduli:
        if q < 2:
            raise ValueError("modulus must be at least two")
        step = gcd(q, mandatory_product)
        for A, B in options:
            possible = _centers(q, A, B)
            if not possible or (step > 1 and not any(possible >> r & 1
                                                      for r in range(0, q, step))):
                return False
    return True


def witness(endpoints, mandatory=(), moduli=MODULI):
    """Return one surviving pair, or None proving ordered exclusion."""
    B = pool(mandatory)
    P = pool(set(endpoints).difference(B))
    product = prod(B)
    moduli = tuple(moduli)
    seen = []
    for s in states(P, B):
        for t in seen:
            if passes(P, product, s, t, moduli):
                return t, s
        seen.append(s)
    return None


def obstruction(u, v, mandatory=None, moduli=MODULI):
    if min(u, v) < 1 or gcd(u, v) != 1 or u == v:
        raise ValueError("expected a reduced positive ratio other than one")
    B = tuple(primes(u*v)) if mandatory is None else pool(mandatory)
    if (u*v) % prod(B):
        raise ValueError("mandatory primes must divide UV")
    return witness(primes(abs(u-v)), B, moduli) is None
