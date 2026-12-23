"""Recheck exclusions with direct intersections of possible starts."""
from functools import lru_cache
from itertools import product
from math import isqrt, prod

from audit_thue import allowed, check_support, choices
from linked_exponent_sieve import feasible, system

if not __debug__:
    raise RuntimeError("Enable assertions")


def two(x, S):
    # Test every parity separately, with the old affine solver of
    # linked_exponent_sieve.py instead of computing a kernel basis.
    pools = []
    for i, s in enumerate(S):
        pool = []
        W = [tuple(0 for p in t) for t in S]
        for bits in product(range(2), repeat=len(s)):
            W[i] = bits
            if feasible(system(S,W)[i]):
                v = prod(p for p,b in zip(s,bits) if b)
                if i == 1 or x%2 == 0 or v%8 == 1:
                    pool.append(v)
        pools.append(pool)
    return [t for t in product(*pools) if len(set(t))==3]


def odd(x, S, r):
    pools = [list(choices(S,i,r)) for i in range(3)]
    A,B,C = [{v:allowed(x,i,v,r,r*r) for v in pool} for i,pool in enumerate(pools)]
    return [(u,v,w) for u,v,w in product(*pools)
            if (u,v,w).count(1)<2 and A[u] & B[v] & C[w]]


@lru_cache(None)
def power_sets(q, r):
    return {pow(i,r,q) for i in range(1,q)}


def mask(q, r, a, i):
    return sum(1 << ((a*u-i)%q) for u in power_sets(q,r))


def local(x, t, r, q):
    if (q-1)%r:
        return (1 << (q-2))-2
    m = (1 << (q-2))-2
    for i,z in enumerate(t):
        m &= mask(q,r,(x+i)*z,i)
    return m


def audit(x,S,d,last):
    check_support(x,S)
    qs = [q for q in range(3,500,2) if all(q%p for p in range(2,isqrt(q)+1))
          and all(q not in s for s in S)]
    parts = []
    for r in (2,3,5,7):
        if d%r:
            continue
        T = two(x,S) if r==2 else odd(x,S,r)
        for q in qs:
            if (q-1)%r or not T:
                continue
            A,B,C = [{v:mask(q,r,(x+i)*v,i) for v in {t[i] for t in T}}
                     for i in range(3)]
            assert all(mask(q,r,x+i,i) & (1 << (x%q)) for i in range(3))
            T = [(a,b,c) for a,b,c in T if A[a] & B[b] & C[c]]
        parts.append([(r,t) for t in T])
    for candidate in product(*parts):
        for q in qs:
            common = (1 << (q-2))-2
            for r,t in candidate:
                common &= local(x,t,r,q)
            if not common:
                break
        else:
            assert x==414 and d==66 and last==89, (x,d,last,candidate)
            for r,t in candidate:
                for i,z in enumerate(t):
                    a,b = (x+i)*z,24+i
                    for p in S[i]:
                        e = 0
                        while a%p==0:
                            a //= p
                            e += 1
                        while b%p==0:
                            b //= p
                            e -= 1
                        assert e%r == 0
                    assert a == b == 1
            # Enumerate entire exponent classes modulo 66 separately.
            pairs = []
            for s, base, i in [((5,83),(2,0),1), ((2,13),(1,1),2)]:
                vals = []
                for a,b in product(range(66),repeat=2):
                    if (a%6,b%6) != base:
                        continue
                    v = s[0]**a * s[1]**b
                    if v%23 == i:
                        vals.append(v)
                pairs.append(vals)
            assert all(not all(mask(q,66,u,1) & mask(q,66,v,2) for q in (67,89))
                       for u,v in product(*pairs))
