"""Common endpoint prime supports for two centers. No height limit."""
from math import gcd
from typing import NamedTuple

from cubic_ratio import primes, solutions
from endpoint_parity import _bit, _systems, _vectors
from inverse_supports import pool


class State(NamedTuple):
    # All fields are binary masks in the same sorted prime pool.
    left: int
    right: int
    allow_left: int
    allow_right: int

    @property
    def product(self):
        return self.left ^ self.right


def states(endpoints, mandatory=()):
    """Yield every PR 9 mask pair with its possible support on each side.

    Bit positions use sorted(set(endpoints) - set(mandatory)).
    An odd prime allowed on both sides may be used on at most one.
    """
    B = pool(mandatory)
    P = pool(set(endpoints).difference(B))
    two = int(2 in P)
    rows = []
    for j, p in enumerate(P):
        if p != 2:
            row = sum(_bit(q, p) << i for i, q in enumerate(P) if q != p)
            rows.append((1 << j, row, _bit(2, p), _bit(-2, p)))
    for r, space in _systems(P, B):
        for l in _vectors(space):
            if l == r:
                continue
            # At an odd center both sides contain 2, even if a bit is zero.
            a = b = (l | r) & two
            for bit, row, pos, neg in rows:
                if not r & bit and (row & r).bit_count() % 2 == pos:
                    a |= bit
                if not l & bit and (row & l).bit_count() % 2 == neg:
                    b |= bit
            yield State(l, r, a, b)


def compatible(s, t, *, ordered=True):
    """Can two different products have common supports under these rules?"""
    if s.product == t.product:
        return False
    if ordered:
        return not ((s.left & ~t.allow_left) | (t.left & ~s.allow_left)
                    | (s.right & ~t.allow_right) | (t.right & ~s.allow_right))
    return not (((s.left | s.right) & ~(t.allow_left | t.allow_right))
                | ((t.left | t.right) & ~(s.allow_left | s.allow_right)))


def witness(endpoints, mandatory=(), *, ordered=True):
    """First compatible pair of masks, or None proving exclusion."""
    seen = []
    for s in states(endpoints, mandatory):
        for t in seen:
            if compatible(s, t, ordered=ordered):
                return t, s
        seen.append(s)
    return None


def obstruction(u, v, mandatory=None):
    """True excludes the reduced cubic ratio. Optional subset of primes of UV."""
    if min(u, v) < 1 or gcd(u, v) != 1 or u == v:
        raise ValueError("expected a reduced positive ratio other than one")
    B = tuple(primes(u*v)) if mandatory is None else pool(mandatory)
    if any(u*v % q for q in B):
        raise ValueError("mandatory primes must divide UV")
    return witness(primes(abs(u-v)), B) is None


def filtered_solutions(u, v, mandatory=None):
    if u == v or not obstruction(u, v, mandatory):
        yield from solutions(u, v)
