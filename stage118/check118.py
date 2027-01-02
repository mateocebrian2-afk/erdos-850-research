#!/usr/bin/env python3
"""Independent finite checks for Stage 118. No external packages."""
from math import gcd


def primes(n):
    ps = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            ps.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return ps + ([n] if n > 1 else [])


def closure(gens, m):
    seen = {1 % m}
    stack = list(seen)
    while stack:
        x = stack.pop()
        for q in gens:
            y = x*q % m
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def check_fibers():
    count = mixed = 0
    for M in range(1, 61):
        for B in range(1, M+1):
            if M % B:
                continue
            for C in range(1, 24):
                if gcd(C, M) != 1:
                    continue
                direct = {}
                for x in closure(primes(B), M*C):
                    direct.setdefault(x % M, set()).add(x % C)
                for t, vals in direct.items():
                    g = gcd(t, M)
                    L = M//g
                    qs = [p for p in primes(g) if L % p]
                    def kernel(ps):
                        return {a % C for a in closure(ps, L*C) if (a-1) % L == 0}
                    H = kernel(qs)
                    for n in vals:
                        assert vals == {n*a % C for a in H}
                    if len(qs) >= 2:
                        sep = closure([a for p in qs for a in kernel([p])], C)
                        assert sep <= H
                        if sep != H:
                            if mixed == 0:
                                print("Mixed generators needed at (M,B,C,t):", (M,B,C,t),
                                      "joint:", sorted(H), "separate:", sorted(sep))
                            mixed += 1
                    count += 1
    assert mixed > 0
    print("Coset fibers:", count, "strict joint gains:", mixed)


def Z(z, u, v):
    return u*(z+1)*(z+2)+v, u*z*(z+2)+v, u*z*(z+1)+v


def check_curve():
    count = 0
    for u in range(1, 12):
        for v in range(1, 12):
            for C in range(1, 40, 2):
                if gcd(C, 2*u) != 1:
                    continue
                param = {tuple(x % C for x in Z(z, u, v)) for z in range(C)}
                curve = set()
                for a in range(C):
                    for b in range(C):
                        c = (2*b+2*u-a) % C
                        if ((a-c)**2-4*u*(b+u-v)) % C == 0:
                            curve.add((a,b,c))
                assert param == curve and len(param) == C
                count += 1
    print("Curve images:", count)


def check_pair():
    u = 2**24+1
    assert 5*6710887 == 2*u+1 and u % 97 == 0
    for C in (47, 139, 47*139):
        sets = [{a % C for a in closure([p], 97*C) if a % 97 == 1}
                for p in (5, 2, 6710887)]
        zs = [z for z in range(C) if all(x % C in S for x, S in zip(Z(z,u,1),sets))]
        assert bool(zs) == (C != 6533)
        print("Stage 116 external projection at", C, "z:", zs)


def check_height():
    count = 0
    for u in range(1, 13):
        for v in range(1, 13):
            if gcd(u, v) != 1 or u == v:
                continue
            for z in range(18):
                zs = Z(z, u, v)
                cs = [gcd(x,v) for x in zs]
                ts = [x//c for x,c in zip(zs,cs)]
                prev, tr = 2, u
                for n in range(1,7):
                    K = v**(2*n) + 2**n*abs(tr)*v**n + (4*u*v)**n
                    for j in (0,2):
                        m = ts[j]
                        assert gcd(m,u) == 1
                        for i in (1,2-j):
                            k = -1 if i == 1 else 2
                            t = 1+z % 5
                            s = t*pow(ts[i],n,m) % m
                            while s == 0 or gcd(s,u) != 1:
                                s += m
                            w = cs[i]**n*s
                            F = w*w-k**n*tr*w*t+(k*k*u*v)**n*t*t
                            assert F % m == 0 and m <= abs(F) <= K*max(s,t)**2
                            count += 1
                    prev, tr = tr, u*tr-u*v*prev
    print("Trace and height checks:", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    check_fibers()
    check_curve()
    check_pair()
    check_height()
    print("PASS")

