"""Endpoint squareclasses before assigning prime supports or computing units."""
from math import gcd, prod

from affine_endpoints import solve
from cubic_ratio import primes, solutions
from inverse_supports import pool


def _bit(a, p):
    # Only called for units at odd primes.
    return int(pow(a, (p-1)//2, p) == p-1)


def _vectors(space):
    if space is None:
        return
    x, basis, _ = space
    for i in range(1 << len(basis)):
        if i:
            x ^= basis[(i & -i).bit_length()-1]
        yield x


def _systems(P, B):
    """Yield (right mask, affine left space), including possible zero products."""
    size = len(P)

    def row(q):
        return sum(_bit(p, q) << j for j, p in enumerate(P) if p != q)

    left = [(row(q), _bit(-1, q)) for q in B if q != 2]
    right = solve([(a, 0) for a, _ in left], size)
    internal = [(j, p, row(p)) for j, p in enumerate(P) if p != 2]
    # Two independent characters identify the odd residue mod 8.
    minus = sum(1 << j for j, p in enumerate(P) if p % 4 == 3)
    two = sum(1 << j for j, p in enumerate(P) if p % 8 in (3, 5))
    for r in _vectors(right):
        rows = left.copy()
        for j, p, a in internal:
            if r >> j & 1:
                rows.extend([(1 << j, 0), (a, _bit(-2, p))])
            elif ((a & r).bit_count() & 1) != _bit(2, p):
                rows.append((1 << j, 0))
        if 2 in P:
            # Odd center: one endpoint has exact valuation 1 at 2.
            # The sorted pool has 2 at bit zero.
            extra = [] if r & 1 else [(1, 1)]
            yield r, solve(rows + extra, size)
            if r & 1:
                continue
            rows.append((1, 0))
        # Even center, including when 2 is in the pool but unused.
        a = (minus & r).bit_count() & 1
        b = (two & r).bit_count() & 1
        rows.extend([(minus, a ^ 1), (two, a ^ b)])
        yield r, solve(rows, size)


def _integer(P, mask):
    return prod(p for j, p in enumerate(P) if mask >> j & 1)


def classes(endpoints, mandatory, limit=None):
    """Necessary sf(T^2-1) values, optionally stopping after limit distinct ones."""
    if limit is not None and limit < 1:
        raise ValueError("positive limit required")
    B = pool(mandatory)
    P = pool(set(endpoints).difference(B))
    seen = set()
    for r, space in _systems(P, B):
        for l in _vectors(space):
            d = l ^ r
            if d and d not in seen:
                seen.add(d)
                yield _integer(P, d)
                if limit is not None and len(seen) >= limit:
                    return


def obstruction(u, v, mandatory=None):
    """True proves exclusion. Optionally use only selected prime factors of UV."""
    if min(u, v) < 1 or gcd(u, v) != 1 or u == v:
        raise ValueError("expected a reduced positive ratio other than one")
    B = tuple(primes(u*v)) if mandatory is None else pool(mandatory)
    if any(u*v % q for q in B):
        raise ValueError("mandatory primes must divide UV")
    return len(list(classes(primes(abs(u-v)), B, limit=2))) < 2


def filtered_solutions(u, v, mandatory=None):
    """Use the parity screen before the exact cubic-ratio solver."""
    if u == v or not obstruction(u, v, mandatory):
        yield from solutions(u, v)
