"""Reference lift for arbitrary witness multiplicities. Python 3.9+.

p must be prime. Enumeration of the initial residues is intended for small p.
The returned sets are necessary conditions only.
"""
from math import gcd


def valuation(x, p):
    if x <= 0 or p < 2:
        raise ValueError("positive integer and prime required")
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def parameters(row, p):
    h, i, j, a, b = row
    if min(row) < 1 or h%2 or not (i*j)%2 or gcd(i,j) != 1:
        raise ValueError("invalid exponent row")
    if gcd(a,h*i) != 1 or gcd(b,h*j) != 1 or h*i <= 6*a:
        raise ValueError("row is not reduced or T too small")
    beta = b*i
    W = h*i*j+a*j+3*beta
    s, g, c = (valuation(x,p) for x in (W,beta,h))
    if p < 5 or (p-1) % (2*(h & -h)) or (i*j)%p == 0 or s-g <= c:
        raise ValueError("inadmissible prime")
    return W, beta, s, g, c


def lift(row, p, k, side):
    """Given positive excess >= k, return modulus and residues for A or B."""
    if side not in ("A","B") or k < 1:
        raise ValueError("side A or B and k >= 1 required")
    W, beta, s, g, c = parameters(row,p)
    h, i, j, a, b = row
    ps, pg, pc, pd = p**s, p**g, p**c, p**(s-g)
    norm = ps*pd
    u = -(W//ps)*pow(beta//pg,-1,p) % p
    n = 1
    while n < k:
        n = min(k, 2*n)
        q = p**n
        x, y = 1+pd*u, 1-pd*u
        big = q*norm
        X = pow(x,W-beta-1,big)
        Y = pow(y,beta-1,big)
        val = (x*X-y*Y) % big
        der = ((W-beta)*X+beta*Y) % big
        assert val % norm == der % ps == 0
        u = (u-val//norm*pow(der//ps,-1,q)) % q

    x, y = 1+pd*u, 1-pd*u
    big = norm*p**k
    assert pow(x,W-beta,big) == pow(y,beta,big)
    E = h*(i if side == "A" else j)
    mult, const = (x,1) if side == "A" else (x*x,y)
    precision = k+s-g-c
    modulus = p**precision
    roots = []
    for r in range(1,p):
        if pow(r,h,p) != p-1:
            continue
        n = 1
        while n < precision:
            n = min(precision,2*n)
            q = p**n
            val = (mult*pow(r,E,pc*q)+const) % (pc*q)
            assert val % pc == 0
            der = mult*(E//pc)*pow(r,E-1,q) % q
            r = (r-val//pc*pow(der,-1,q)) % q
        assert (mult*pow(r,E,pc*modulus)+const) % (pc*modulus) == 0
        assert valuation(pow(r,h,p**(s-g+1))+1,p) == s-g
        roots.append(r)
    assert len(roots) == gcd(h,p-1)
    return modulus, sorted(roots)


def band(row, primes, lower):
    """Return possible small representatives before the prime-power filter.

    primes must be the full list of admissible primes. The band is
    lower <= m < lower**2. No factorization or primality test is done here.
    """
    h, i, j, a, b = row
    t, v = h*i//2, b+h*j
    M = max(t,v)
    f = len(primes)
    if f < 2 or len(set(primes)) != f or lower < 3**M:
        raise ValueError("invalid band or list")
    side = "A" if t >= v else "B"
    out = {}
    for p in primes:
        k = 1
        while p**(k*f) <= lower:
            k += 1
        mod, roots = lift(row,p,k,side)
        assert mod**M > lower**2
        out[p] = [r for r in roots if 1 < r and r**M < lower**2]
    return side, out
