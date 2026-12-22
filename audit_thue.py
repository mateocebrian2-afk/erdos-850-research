"""Recheck each odd-degree exclusion by enumerating powers in residue rings."""
from itertools import product
from functools import lru_cache
from math import gcd, isqrt, prod


def check_support(x, S):
    for i, primes in enumerate(S):
        n = x + i
        for p in primes:
            assert p >= 2 and n % p == 0
            assert all(p % a for a in range(2, isqrt(p)+1))
            while n % p == 0:
                n //= p
        assert n == 1


def choices(S, i, r):
    # Enumerate differences of valuations, with no row reduction.
    tests = [q for j in range(3) if j != i for q in S[j] if (q-1) % r == 0]
    for exps in product(range(r), repeat=len(S[i])):
        v = prod(p**e for p,e in zip(S[i], exps))
        if all(pow(v, (q-1)//r, q) == 1 for q in tests):
            yield v


@lru_cache(None)
def powers(m, r):
    return {pow(z,r,m) for z in range(m) if gcd(z,m)==1}


def allowed(x, i, v, r, m):
    # Possible residues of the partner start y. At a nonunit keep
    # every multiple of r^2 and allow valuation 1 only in its class.
    a = (x+i)*v
    if m == r*r and (x+i)%r == 0:
        k = 0
        while a%r == 0:
            k += 1
            a //= r
        if k%r == 1:
            return {(z-i)%m for z in range(0,m,r)}
        return {(-i)%m}
    return {(a*z-i)%m for z in powers(m,r)}


def verify(x, S, r, last):
    check_support(x,S)
    pools = [list(choices(S,i,r)) for i in range(3)]
    assert all(1 in pool for pool in pools)
    if not last:
        assert sum(len(pool)==1 for pool in pools) >= 2
        return
    todo = [t for t in product(*pools) if sum(v!=1 for v in t)>=2]
    mods = [r*r]
    if last != r*r:
        mods.extend(q for q in range(2,last+1) if (q-1)%r == 0
                    and all(q%z for z in range(2,isqrt(q)+1))
                    and all(q not in row for row in S))
    for m in mods:
        A,B,C = [{v:allowed(x,i,v,r,m) for v in pool} for i,pool in enumerate(pools)]
        assert x%m in A[1] & B[1] & C[1]
        todo = [(a,b,c) for a,b,c in todo if A[a] & B[b] & C[c]]
        if not todo:
            break
    assert not todo, (x,r,last)
