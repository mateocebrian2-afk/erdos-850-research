"""Exact checks for the two four-term notes. Python 3 and SymPy."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod
import sympy as sp


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def constants():
    # The positive branch contains the critical point and the tangent point.
    z = sp.Symbol("z")
    phi = 9*(1+(2*z-1)**2)/sp.Integer(32)+(1-z)**2/2
    minimum, point = sp.Rational(17, 26), sp.Rational(11, 14)
    check(phi.diff(z).subs(z, minimum) == 0)
    check(phi.subs(z, minimum) == F(153, 416))
    check(phi.subs(z, point) == F(621, 1568))
    check(phi.diff(z).subs(z, point) == F(3, 7))
    base = F(11, 112)
    check(phi.subs(z, point)-2*base == F(313, 1568))
    check(phi.subs(z, point)-4*base == F(5, 1568))
    old = 3*(1+(2*z-1)**2)/sp.Integer(16)+(1-z)**2
    check(sp.expand(old-3*base-F(7, 4)*(z-point)**2) == 0)
    P = (1-point)**2/2
    check(2*base-2*P == F(59, 392))
    check(3*base-2*P == F(3, 16)*(1+(2*point-1)**2))
    e = F(1, 100000)
    error_sq = (F(9, 49)*F(4, 7)+F(1, 49))*3*e
    margin = F(5, 1568)-4*e-F(1, 1000)
    check(margin > 0 and margin**2 > error_sq)
    split = 3*(1+(2*z-1)**2)/sp.Integer(16)+(1-z)**2/2
    check(split.diff(z).subs(z, F(7, 10)) == 0)
    check(split.subs(z, F(7, 10)) == F(21, 80))
    check(F(2, 5)*F(21, 80) == F(21, 200))
    print("Minimum 153/416, tangent, residuals 313/1568 and 5/1568,")
    print("neighborhood 1/100000, split bound 21/200, square class 59/392: OK")


def pointwise_grid():
    # Integer scale, including the case of a discounted omitted group.
    total = corrections = 0
    D = 8
    for s, t, u in product(range(D+1), repeat=3):
        if t > s:
            continue
        c = D-u
        j_twice = 3*c+max(0, 2*s-D-u)+2*max(0, s+t-D-u)
        check(j_twice == max(3*c, 2*(c+s-u), 2*(2*s+t-3*u)))
        for U, V, w1, w2 in product(range(D+1), repeat=4):
            if min(U, V, w2) < s-u or w1 < t-u:
                continue
            if any(a+b < c for a, b in combinations((U, V, w1, w2), 2)):
                continue
            J = U+V+w1
            check(2*J >= j_twice)
            check(2*(U+V+w2) >= 3*max(c, 2*(s-u)))
            if t < u < s:
                check(16*w2+6*J >= 8*c+3*j_twice)
                corrections += int(2*w2 < c)
            total += 1
    check(corrections > 0)
    print("Pointwise grid:", total, "admissible cases,", corrections, "shortfalls")


def laurent():
    t, l, z, R = sp.symbols("theta lambda z R")
    for a, b in [(-2, -1), (-1, 1), (1, 2)]:
        d = b-a
        m = d*(t+1/t)/4-(a+b)*sp.Rational(1, 2)
        n = m-d*l*(t-1/t)/4
        check(sp.cancel((m-n)**2-l**2*(m+a)*(m+b)) == 0)
        check(sp.cancel(4*t*n-d*(1-l)*t**2+2*(a+b)*t-d*(1+l)) == 0)
        for h, sign in [(a, -1), (b, 1)]:
            check(sp.cancel(4*t*(n+h)**2/(m+h)
                            - d*((1-l)*t+sign*(1+l))**2) == 0)
        if d == 1:
            pm = b*R-a*z**2
            check(sp.expand(sp.discriminant(pm, z)-8*R) == 0)
            check(sp.expand(sp.discriminant(pm-R*z, z)-R*(R+8)) == 0)
    print("Three Laurent parametrizations and both consecutive discriminants: OK")


def split_examples():
    # (a+b sqrt(2))=(1+sqrt(2))**r gives neighboring a^2 and 2b^2.
    a, b = 1, 0
    count = 0
    for r in range(1, 101):
        a, b = a+2*b, a+b
        check(abs(a*a-2*b*b) == 1)
        if r < 3:
            continue
        for dh, zh, zl in [(1, a, b), (2, b, a)]:
            dl = 2//dh
            Yh, Yl = dh*zh**2, dl*zl**2
            m = 2*Yh-Yl
            plus, minus = dh*zh+zl, dh*zh-zl
            check(plus > minus > 0 and dl*plus*minus == m)
            check((2*dh) % gcd(plus, minus) == 0)
            check(plus**2 == dh*Yh+Yl//dl+2*dh*a*b)
            check(minus**2 == dh*Yh+Yl//dl-2*dh*a*b)
            count += 1
    print("Consecutive square class 2, both orientations:", count, "factorizations")


def ord_p(n, p):
    check(n > 0)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def grouped_terms():
    # The integer identities hold for arbitrary N,M. Test support claims
    # only at primes at which both entries of a position are divisible.
    shifts = (-1, 0, 1)
    total = local = z_tests = doubling = 0
    for M in range(4, 321):
        for N in range(3, M):
            gap = M-N
            x = {h: N+h for h in shifts}
            y = {h: M+h for h in shifts}
            g = {h: gcd(x[h], y[h]) for h in shifts}
            a = {h: x[h]//g[h] for h in shifts}
            b = {h: y[h]//g[h] for h in shifts}
            c = {h: g[h]//gcd(g[h], b[h]) for h in shifts}
            f = {h: y[h]//gcd(x[h]**2, y[h]) for h in shifts}
            T, rem = divmod(2*gap, prod(g.values()))
            check(rem == 0)
            for i, j in [(-1, 0), (0, 1)]:
                k = -i-j
                S = -3*k
                Z = f[i]*f[j]
                B, W = 4*Z, T*T*g[k]**2*c[i]*c[j]
                check(W*y[i]*y[j] == B*gap**2 and 0 < W < B)
                B1, B3 = (B+W)*a[k], (B-W)*b[k]
                B2 = 2*T*c[i]*c[j]*a[i]*a[j]
                LN, LM = B1+S*(W//g[k]), B3-S*(W//g[k])
                check(LN > 0 and LN+B2 == B3 and B1+B2 == LM)
                check(6*(B+W)*T*g[k]*c[i]*c[j]*T*g[k] <= 192*Z**2)
                total += 1
                E = 6*T*g[k]*c[i]*c[j]*Z*(B*B-W*W)
                for p in (5, 7, 11, 13, 17, 19, 23):
                    if gap % p:
                        continue
                    for h in (i, j):
                        if y[h] % p:
                            continue
                        local += 1
                        if Z % p == 0:
                            check(W % p and LN % p and LM % p)
                            z_tests += 1
                        if c[h] % p == 0:
                            e = 2*ord_p(gap, p)-ord_p(y[h], p)
                            check(e > 0 and (e-ord_p(c[h], p)) % 2 == 0)
                        if (B+W) % p == 0:
                            check(LN % p)
                        if (B-W) % p == 0:
                            check(LM % p)
                        if E % p:
                            check(ord_p(y[h], p) == 2*ord_p(x[h], p))
                            if LN % p == 0:
                                check((2*W-B)*(W-2*B) % p == 0)
                                doubling += 1
                            if LM % p == 0:
                                check((2*W+B)*(W+2*B) % p == 0)
                                doubling += 1
    check(z_tests and doubling)
    print("Two groupings:", total, "shifted cases")
    print("Local divisibility:", local, "cases,", z_tests,
          "at primes of Z,", doubling, "residual overlaps")


if __name__ == "__main__":
    constants()
    laurent()
    split_examples()
    pointwise_grid()
    grouped_terms()
