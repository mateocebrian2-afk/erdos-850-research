"""Odd semiprime endpoint multipliers. Python 3.9+, standard library."""
from collections import Counter
from math import isqrt
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")

def v(n):
    assert n > 0
    return (n & -n).bit_length() - 1

LIMIT = 10**8
def primes(n):
    sieve = bytearray(b'\x01')*(n+1)
    for i in range(2, isqrt(n)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((n-i*i)//i+1)
    return [i for i in range(3,n+1,2) if sieve[i]]

ps = primes(LIMIT//3)
def factors(n):
    n >>= v(n)
    for ell in ps:
        if ell*ell > n:
            break
        if n%ell == 0:
            yield ell
            while n%ell == 0:
                n //= ell
    if n > 1:
        yield n

def allowed(n,p,q,s):
    for ell in factors(n):
        h = v(ell-1)
        if h <= s:
            continue
        exponent = ((ell-1) >> h) << s
        if pow(p,exponent,ell) == pow(q,exponent,ell) == ell-1:
            yield ell

@lru_cache(maxsize=10000)
def powers(x,L):
    y = x
    a = [1]
    while y != 1:
        assert 0 < y < L and len(a) < L
        a.append(y)
        y = y*x%L
    return a

def classes(A,L,even):
    residues = {2 if even else 1}
    for z in A:
        if z == L:
            residues.add(0)
        else:
            residues = {b*t%L for b in residues for t in powers(z%L,L)}
    return residues

def obstruction(p,q):
    if q%8 != 1 or p%8 not in (1,7):
        return "residues"
    K = p*q
    sign = 1 if p%8 == 1 else -1
    u = v(q-1)
    if v(p-sign) != u:
        return "valuations"
    s = v(K-sign)-u
    assert s >= 1
    C = list(allowed(K+1,p,q,s))
    D = list(allowed(K-1,p,q,s))
    if not C or not D:
        return "empty pool"
    for L in ps:
        if L > 499:
            break
        if K%L == 0:
            continue
        pp,qq = pow(p,1<<s,L),pow(q,1<<s,L)
        P = {2*t*pp%L for t in powers(pp*pp%L,L)}
        cs = classes(C,L,sign==1)
        ds = classes(D,L,sign==-1)
        for t in powers(qq*qq%L,L):
            a = t*qq%L
            m = K*a%L
            if ((m*m+2*a-1)%L in P and
                (1+K*(m+1)*((L+1)//2))%L in cs and
                (1+K*(m-1)*((L+1)//2))%L in ds):
                break
        else:
            return L
    return None

if __name__ == "__main__":
    count = Counter()
    pairs = 0
    for i,p in enumerate(ps):
        if p*p >= LIMIT:
            break
        for j in range(i+1,len(ps)):
            q = ps[j]
            if p*q > LIMIT:
                break
            pairs += 1
            for a,b in [(p,q),(q,p)]:
                result = obstruction(a,b)
                count[result] += 1
                if result is None:
                    print("Survivor",a,b,flush=True)
    print("Limit",LIMIT,"distinct products",pairs,"orientations",sum(count.values()))
    print("Residues, valuations, empty pool:",*(count[t] for t in ("residues","valuations","empty pool")))
    print("First obstruction by auxiliary prime:",sorted((t,c) for t,c in count.items() if isinstance(t,int)))
    print("Survivors",count[None])
    assert sum(count.values()) == 2*pairs and not count[None]
