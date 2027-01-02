#!/usr/bin/env python3
"""Independent integer checks, with no external packages or Lean proof inputs."""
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


def check():
    stats = Counter()
    for X in range(7, 193):
        P = X**3-X
        for d in range(1, 513):
            T = 2+d*X
            g = gcd(2, T)
            if (T-2)//g % X:
                continue
            y, values = triple(X, T)
            A, C, E, B, K, J = values
            assert B % X == 0
            stats["central square"] += 1
            if rank(values) < 6:
                assert residual(A*C*B, P) > 1
                stats["dependent"] += 1
                stats["dependent outside Y=X^5"] += y+1 != X**5
        for d in range(1, 257):
            T = 2+d*X**2
            y, values = triple(X, T)
            A, C, E, B, K, J = values
            assert 2*(y+1) % X**3 == 0
            stats["central cubic"] += 1
            L = E//gcd(E, A*C)
            if 2*L*(X+2) <= X**2 or ((X % 3 == 0 or E % 3) and 2*L <= X**2):
                assert residual(A*C*B, P) > 1
                stats["cofactor criterion"] += 1
                stats["cofactor criterion with L>1"] += L > 1
    for X, T, expected in ((8, 34, 5), (9, 38, 5), (12, 40754, 6), (9, 4619, 6)):
        y, values = triple(X, T)
        A, C, E, B, K, J = values
        L = E//gcd(E, A*C)
        assert rank(values) == expected
        if expected == 5:
            assert B % X == 0 and B != X**4
        else:
            assert 2*B % X**2 == 0 and 1 < L and 2*L <= X**2 and X % 3 == 0
        p = min(factors(residual(A*B*C, X**3-X)))
        assert (X**3-X) % p and (y*(y+1)*(y+2)) % p == 0
        print(f"X={X} T={T} y={y} rank={rank(values)} L={L} outside prime={p}")
    for k in sorted(stats):
        print(k, stats[k])
    assert stats["dependent outside Y=X^5"] > 0 and stats["cofactor criterion with L>1"] > 0


if __name__ == "__main__":
    check()
    print("PASS")

