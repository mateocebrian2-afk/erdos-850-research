"""Exact global high-prime-power cover; no gap or radical is an input.
Python 3.10+; test with assertions on."""
from itertools import product
from math import isqrt, prod

def iroot(x, k):
    assert x >= 0 and k > 0
    lo, hi = 0, 1 << ((x.bit_length()+k-1)//k)
    while lo < hi:
        m = (lo+hi+1)//2
        if m**k <= x:
            lo = m
        else:
            hi = m-1
    assert lo**k <= x < (lo+1)**k
    return lo

def spf_table(n):
    s = list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if s[p] == p:
            for j in range(p*p,n+1,p):
                if s[j] == j:
                    s[j] = p
    return s

def factor(n, s):
    assert n >= 1
    while n > 1:
        p = s[n]; e = 0
        while n % p == 0:
            n //= p; e += 1
        yield p,e

def precise_threshold(X,g=7,a=103,b=125):
    return iroot(X**a,b*g)

def reconstruct(X,g=7,a=103,b=125):
    """Return all X<=n<2X with product p^floor(v_p(n+i)/g)>L."""
    assert X >= 2 and g >= 2 and 0 < a < b
    L = precise_threshold(X,g,a,b)
    cap = max(L*L, iroot(2*X+1,g))
    s = spf_table(cap)
    answer = set()
    prefixes = trips = 0
    for q in range(L+1,cap+1):
        f = list(factor(q,s))
        # Last (smallest) prime of the decreasing prefix.
        if q//f[0][0] > L:
            continue
        mods = [p**(g*e) for p,e in f]
        if max(mods) > 2*X:  # N+i <= 2X
            continue
        m = q**g
        assert prod(mods) == m
        basis = [m//c * pow(m//c,-1,c) for c in mods]
        prefixes += 1
        for offsets in product((-1,0,1), repeat=len(mods)):
            trips += 1
            r = sum(-i*v for i,v in zip(offsets,basis)) % m
            n = r + ((X-r+m-1)//m)*m
            if n < 2*X:
                assert all((n+i)%c == 0 for i,c in zip(offsets,mods))
                answer.update(range(n,2*X,m))
    return answer,(L,cap,prefixes,trips)

def direct(X,g,a,b):
    s = spf_table(2*X)
    L = precise_threshold(X,g,a,b)
    vals = [1]*(2*X+1)
    for n in range(1,2*X+1):
        vals[n] = prod(p**(e//g) for p,e in factor(n,s))
    return {n for n in range(X,2*X) if vals[n-1]*vals[n]*vals[n+1] > L}

def smooth_values(primes,B):
    """Enumerates positive S-smooth integers without repeats."""
    def go(i,v):
        if i == len(primes):
            yield v
            return
        p = primes[i]
        while v <= B:
            yield from go(i+1,v)
            v *= p
    yield from go(0,1)

def signature(n,primes):
    sig = []
    for z in (n-1,n,n+1):
        row = []
        for p in primes:
            if z%p == 0:
                row.append(p)
                while z%p == 0:
                    z //= p
        if z != 1:
            return None
        sig.append(tuple(row))
    return tuple(sig)

def partners(N,s):
    ps = sorted({p for z in (N-1,N,N+1) for p,e in factor(z,s)})
    sig = signature(N,ps)
    return {m for m in smooth_values(ps,N-1) if m >= 2 and signature(m,ps) == sig}

def main():
    checks = total = 0
    for g,a,b in ((2,1,2),(3,2,3),(4,9,10),(7,103,125)):
        for X in (16,45,128,321,1000,2048,8192):
            c,stats = reconstruct(X,g,a,b)
            d = direct(X,g,a,b)
            assert c == d, (X,g,stats,c^d)
            checks += 1
            total += len(c)
    for X in (2**16,2**17,2**18):
        c,stats = reconstruct(X)
        assert c == direct(X,7,103,125)
        print("production exact audit",X,stats,len(c))
        checks += 1; total += len(c)
    print("exhaustive band comparisons",checks,"candidate occurrences",total)
    s = spf_table(1001)
    sig = {n: tuple(tuple(p for p,e in factor(z,s)) for z in (n-1,n,n+1)) for n in range(2,1001)}
    for N in range(2,1001):
        assert partners(N,s) == {m for m in range(2,N) if sig[m] == sig[N]}
    print("partner audits",999)
    for t in (20,30,40,50,60):
        c,stats = reconstruct(2**t)
        print("production candidate count",t,stats,len(c))
    print("PASS")
if __name__ == "__main__":
    main()
