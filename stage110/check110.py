#!/usr/bin/env python3
"""Independent integer checks, with no external packages or Lean proof inputs."""
# The exact rank and multiplier routines are shared with Stage 108.
from collections import Counter
from fractions import Fraction
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Run without -O")


def factors(n):
    assert n > 0
    f = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            f[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] += 1
    return f


def residual(n, p):
    while (d := gcd(n, p)) != 1:
        n //= d
    return n


def rank(v):
    # A prime on a single column proves that column independent.
    v = list(v)
    pivots = 0
    while v:
        z = prod(v)
        for a in v:
            if residual(a, z//a) > 1:
                v.remove(a)
                pivots += 1
                break
        else:
            break
    fs = [factors(a) for a in v]
    rows = {}
    for p in set().union(*fs):
        row = [Fraction(f[p]) for f in fs]
        for j in range(len(row)):
            a = row[j]
            if a:
                if j not in rows:
                    rows[j] = [b/a for b in row]
                    break
                row = [b-a*c for b, c in zip(row, rows[j])]
    return pivots+len(rows)


def triple(X, T):
    x = X-1
    y = x+T*(X**3-X)//2
    assert (y+1) % X == 0
    A, B, C = (y//x, (y+1)//X, (y+2)//(X+1))
    assert (A*x, B*X, C*(X+1)) == (y, y+1, y+2)
    g = gcd(2, T)
    J, K, E = T//g, (T-2)//g, T+1
    assert 2//g*B+K == J*X**2
    G = gcd(E, X**2-1)
    U, V = E//G, (X**2-1)//G
    assert (4*A*C) % G == 0
    assert gcd(4*A*C//G, G) == gcd(4*U-3*V, G)
    assert gcd(2*B, X**2) == gcd(U+3*V, X**2)
    return y, (A, C, E, B, K, J)


def growth_test():
    stats = Counter()
    witnesses = []
    for X in range(7, 257):
        P = X**3-X
        for T in range(3, 2049):
            if (T*P//2) % X:
                continue
            y, values = triple(X, T)
            A,C,E,B,K,J = values
            W = gcd(X, pow(K, X, X))
            F = X//W
            assert W*F == X and gcd(F,K) == 1
            assert residual(X,K) == F
            if (X % 3 or K % 9) and W*W >= X:
                stats['tested by size'] += 1
                if F > 1:
                    stats['beyond support criterion'] += 1
                    r = rank(values)
                    if r < 6:
                        stats['also dependent'] += 1
                        assert residual(A*B*C, P)>1
                        if r==5 and len(witnesses)<5:
                            witnesses.append((X,T,y,W,F,values))
    print("Center criterion",dict(stats))
    print("Examples (X,T,y,W,F,(A,C,E,B,K,J))")
    for row in witnesses:
        print(row)


def odds():
    # The exponents in a row are u, a-1 and b-1.
    from itertools import product
    rows = [(0,0,0)]
    m = 1

    def ok(row,p):
        u,a,b = row
        q = (3*pow(2,u,p)+1)%p
        K,B = pow(q,a+1,p),pow(q,b+1,p)
        if p==5:
            return q in (2,3) and K in (1,4) and B in (2,3)
        n = (2*B+K)%p
        if p in (9,25):
            return n==0
        if not q and p%8 not in (1,7):
            return False
        # Independently solve the linear equation for z squared.
        j = (K+2)%p
        if not n:
            return True
        if not j:
            return False
        v = n*pow(j,-1,p)%p
        if v==1:
            return (K+3)%p==0
        return v*B*B%p!=1 and pow(v,(p-1)//2,p)==1

    for k,ps in [(4,[5]),(3,[9,7,13]),(5,[25,11,31,61]),(3,[19,37,181]),(2,[41,73])]:
        lifts = [tuple(x+m*i for x,i in zip(s,inc))
                 for s in rows for inc in product(range(k),repeat=3)]
        rows = [r for r in lifts if all(ok(r,p) for p in ps)]
        m *= k
        print("Period, candidates, survivors",m,len(lifts),len(rows))
    assert not rows


def pell():
    from math import isqrt
    n = 0
    for W in range(2,257):
        if len(factors(W))<2:
            continue
        for X in range(2,3001):
            g = gcd(X,W)
            if g <= 1:
                continue
            n2 = (W*W+1)*X*X-W*W
            N = isqrt(n2)
            if N*N==n2 and W//g>1:
                n += 1
                assert len(factors(W//g))>=2, (W,N,X,g)
    print("Nontrivial square solutions tested",n)


if __name__ == "__main__":
    growth_test()
    odds()
    pell()
