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


def examples():
    # Test support containment without requiring X | B.
    s = Counter()
    witnesses = {}
    for X in range(7, 257):
        P = X**3-X
        rad = prod(factors(X))
        for d in range(1, 257):
            T = 2+rad*d
            if (T*P//2) % X:
                continue
            y, values = triple(X, T)
            A, C, E, B, K, J = values
            if K % rad:
                continue
            s["support"] += 1
            if B % X:
                s["support without square"] += 1
                r = rank(values)
                if r < 6:
                    s["dependent without square"] += 1
                    assert residual(A*C*B, P) > 1
                    if r == 5:
                        s["rank five without square"] += 1
                        if X not in witnesses:
                            witnesses[X] = (X, T, y, values)
        for d in range(1, 257):
            T = 2+X*d
            if (T*P//2) % X:
                continue
            y, values = triple(X, T)
            A, C, E, B, K, J = values
            assert 2*B % X == 0
            L = E//gcd(E, A*C)
            Q = gcd(X, 2*B//X)
            s["relaxed square"] += 1
            if L == 1 or (9*L*L <= X and (X % 3 == 0 or E % 3)) or Q >= 3*L:
                s["cofactor criterion"] += 1
                assert residual(A*C*B, P) > 1
                if 2*B % (X*X):
                    s["cofactor without cubic"] += 1
                    if L > 1:
                        s["cofactor without cubic, L>1"] += 1
    print(dict(s))
    print("Sample rank-five cases (X,T,y,(A,C,E,B,K,J))")
    for row in list(witnesses.values())[:4]:
        print(row)
    for X,T in [(7,9),(41,4471)]:
        y,v = triple(X,T)
        A,C,E,B,K,J = v
        L = E//gcd(E,A*C)
        assert rank(v)==6 and 2*B % X==0 and 2*B % (X*X) and residual(A*C*B,X**3-X)>1
        assert L==1 or (9*L**2<=X and E%3!=0)
        print("Rank six",X,T,y,L,v)


def rational():
    # The numerical inequality is automatic for a reduced nonintegral step.
    # Check the sharper equality classification before assuming any support match.
    stats = Counter()
    for X in range(2, 241):
        P = X**3-X
        for b in range(1, 13):
            for a in range(1, 241):
                if (a*P) % (2*b):
                    continue
                Y = X+a*P//(2*b)
                g = gcd(2*(Y-X),P)
                D,t = P//g,2*(Y-X)//g
                R = X**2//gcd(X**2,2*D*Y)
                U = (t+D)//gcd(t+D,X**2-1)
                stats["pairs"] += 1
                stats["nonintegral"] += D>1
                if X >= max(9*D**2*R**3*U,6*D*R**3*U**2):
                    assert D==1 and t in (2,3*X+2)
                    assert any(residual(Y+i,X+i)>1 or residual(X+i,Y+i)>1 for i in (-1,0,1))
                    stats["exceptional steps"] += 1
    print("Rational steps, representations counted with repetition",dict(stats))


if __name__ == "__main__":
    examples()
    rational()
