"""Refine PR 10 by testing full units with disjoint prime assignments."""
from functools import lru_cache
from math import gcd, lcm
from cubic_ratio import primes
from growth_screen import growth_pairs


def split(z, p):
    h = 0
    while z % p == 0:
        z //= p
        h += 1
    return h, z


@lru_cache(maxsize=16384)
def order(a, p):
    n = p-1
    for f in primes(n):
        while n % f == 0 and pow(a, n//f, p) == 1:
            n //= f
    return n


def generated(target, generators, p):
    d = lcm(*(order(g % p, p) for g in generators))
    return pow(target, d, p) == 1


def joint(target, generators, m):
    # All generators are units. Positive exponents realize the entire subgroup.
    seen = {1}
    todo = [1]
    while todo:
        a = todo.pop()
        for g in generators:
            b = a*g % m
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return target % m in seen


def side(s, p, q, G, delta, v, r, cap):
    # m-s grows at p. The opposite endpoint m+s grows at q.
    h, z = split(delta, p)
    if r % p == 0:
        if h < 2:
            return False
        # The exponent at p is unknown. Relax its range.
        fixed, own, target, G = 1, 1, 0, G+(p,)
    else:
        fixed, own, target = p**h, p, s*z*pow(r*v, -1, p) % p
        if not generated(target, G, p):
            return False
    if not cap or q == 2:
        return True
    # m-s = (m+s) - 2s. Modulo odd q the foreign residue is a unit.
    foreign, modulus = -2*s, q
    k, w = split(delta, q)
    if r % q and own*q**(k+1) <= cap:
        modulus = q**(k+1)
        foreign += q**k * (-s*w*pow(r*v, -1, q) % q)
    foreign = foreign*pow(fixed, -1, modulus) % modulus
    if not generated(foreign, G, q):
        return False
    if own*modulus > cap:
        return True
    crt = target + own*((foreign-target)*pow(own, -1, modulus) % modulus)
    return joint(crt, G, own*modulus)


def unit_pairs(u, v, r=3, cap=0):
    """cap=0 tests only growth units. Positive cap adds foreign constraints."""
    if cap < 0:
        raise ValueError("nonnegative cap required")
    P = None
    for p, q in growth_pairs(u, v, r):
        if P is None:
            P = tuple(primes(abs(u-v)))
        odd = tuple(a for a in P if a not in (2, p, q))
        # Unused odd primes can be assigned arbitrarily with neutral exponents.
        for mask in range(1 << len(odd)):
            L = tuple(a for j, a in enumerate(odd) if mask >> j & 1)
            R = tuple(a for j, a in enumerate(odd) if not (mask >> j & 1))
            if 2 in P:
                if p != 2:
                    L += (2,)
                if q != 2:
                    R += (2,)
            if side(1, p, q, L, u-v, v, r, cap) and side(-1, q, p, R, u-v, v, r, cap):
                yield p, q
                break
