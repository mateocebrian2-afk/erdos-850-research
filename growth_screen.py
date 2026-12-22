"""Necessary growth at both endpoints for a reduced odd-power ratio m^r/n."""
from math import gcd

from cubic_ratio import primes, solutions


def _requests(p, sign, delta, v, r, P):
    """Empty tuple if no helper is needed, else a tuple of eligible helpers.

    None means a helper is needed but unavailable. P is the full prime pool.
    """
    if r % p == 0:
        return () if delta % (p*p) == 0 else None
    if p == 2:
        return ()
    while delta % p == 0:
        delta //= p
    if pow(sign * delta * r * v, p//2, p) == 1:
        return ()
    return tuple(q for q in P if q != p and pow(q, p//2, p) == p-1) or None


def growth_pairs(u, v, r=3):
    """Yield possible primes of increasing valuation on the left and right."""
    if min(u, v, r) < 1 or r % 2 == 0 or gcd(u, v) != 1 or u == v:
        raise ValueError("distinct coprime positive u,v and positive odd r required")
    P = tuple(primes(abs(u-v)))
    left, right = ({p: _requests(p, s, u-v, v, r, P) for p in P}
                   for s in (1, -1))
    for p, A in left.items():
        if A is None:
            continue
        for q, B in right.items():
            if p == q or B is None:
                continue
            # Odd primes on opposite sides cannot be shared, even as helpers.
            if A and B:
                ok = any((a == 2 or a != q) and (b == 2 or b != p)
                         and (a != b or a == 2) for a in A for b in B)
            elif A:
                ok = any(a == 2 or a != q for a in A)
            elif B:
                ok = any(b == 2 or b != p for b in B)
            else:
                ok = True
            if ok:
                yield p, q


def obstruction(u, v, r=3):
    """True proves exclusion, False makes no existence claim."""
    return next(growth_pairs(u, v, r), None) is None


def filtered_solutions(u, v):
    """Apply the screen before the project's cubic inversion."""
    if u == v or not obstruction(u, v):
        yield from solutions(u, v)
