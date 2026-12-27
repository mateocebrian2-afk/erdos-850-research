"""Reproduce the finite checks in the three notes. Run with Python 3 and SymPy."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, prod
import sympy as sp


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def sf(n):
    return int(prod(p for p, r in sp.factorint(n).items() if r % 2))


def root(n):
    r = isqrt(n)
    check(r*r == n, n)
    return r


def coeffs():
    s, b, d = sp.symbols("s b d", positive=True)
    K = (d+1)/2
    opt = (K+b)/(K+2*b)
    f = K*(1-s)**2+b*(1+(2*s-1)**2)/2
    c = b*(d+1+2*b)/(3*(d+1+4*b))
    check(sp.cancel(f - 3*c - (K+2*b)*(s-opt)**2) == 0)
    z = sp.Symbol("z", real=True)
    check(sp.expand(sp.integrate(6*s-4-2*z, (z, 0, 3*s-2)) - (3*s-2)**2) == 0)
    for v, expected in [
        (F(3, 8), [F(11,112), F(5,48), F(19,176), F(431,784), F(943,1568), F(265,392)]),
        (F(3, 5), [F(8,55), F(7,45), F(13,80), F(481,605), F(562,605), F(125,121)])]:
        cs = [v*(m+1+2*v)/(3*(m+1+4*v)) for m in range(1, 21)]
        check(all(a < b0 < v/3 for a, b0 in zip(cs, cs[1:])))
        s0 = (1+v)/(1+2*v)
        I = (1+(2*s0-1)**2)/2
        bounds = [3*v*I-2*cs[0], v*(2+(3*s0-2)**2)-2*cs[0], v*(2*I+1)-2*cs[0]]
        check(cs[:3]+bounds == expected)
        check(v/6 < F(1,9) and v/2 < F(3,5)**2)
        check((cs[1]+cs[2])/2 == (F(7,66) if v == F(3,8) else F(229,1440)))
        print("b =", v, "| c1, c2, c3 =", *cs[:3], "| doubling (base, X, Y) =", *bounds)


def trace(r, t):
    a, b = 2, t
    for _ in range(r):
        a, b = b, t*b-a
    return a


def primitive(t):
    # A proper positive unit power has trace P_j(v), v>=3.
    for j in range(2, t.bit_length()+1):
        if trace(j, 3) > t:
            break
        for v in range(3, isqrt(t+2)+1):
            if trace(j, v) == t:
                return False
    return True


def identities():
    t, l, w = sp.symbols("t l w")
    for k in (-1, 1):
        for lam in (0, l):
            poly = (1-lam)*t*t + 6*k*t + (1+lam)
            check(sp.cancel(t*t*poly.subs(t, 1/t) - poly.subs(l, -l)) == 0)
            for sign in (-1, 1):
                r = (-3*k+sign*sp.sqrt(8+lam**2))/(1-lam)
                check(sp.cancel(poly.subs(t, r)) == 0)
        m = (t + 1/t + 6*k)/4
        n = m - l*(t-1/t)/4
        check(sp.cancel((m-n)**2-l*l*(m-k)*(m-2*k)) == 0)
    for a in range(3, 30, 2):
        P = trace(a, sp.Poly(t, t)).as_expr()
        for sign in (-1, 1):
            K = sp.cancel((P-2*sign)/(t-2*sign))
            check(K.is_polynomial(t) and K.subs(t, 2*sign) == a*a)
            check(sp.cancel((P-2*sign).subs(t, w+1/w) - (w**a-sign)**2/w**a) == 0)
    print("Both shifts, four root formulas, reciprocity, odd trace factors through 29: OK")


def lifts(limit, old):
    counts = Counter()
    for l in range(3, limit+1):
        if old and not primitive(4*l+2):
            continue
        di, dj = sf(l), sf(l+1)
        D = di*dj
        C, S = 2*l+1, 2*root(l*(l+1)//D)
        check(C*C-D*S*S == 1)
        for gap in range(1, l):
            counts["pairs"] += 1
            R = F(gap*gap, l*(l+1))
            W, Z = R.numerator, R.denominator
            Q = Z-W
            check(Z == prod(h//gcd(h, (h-gap)**2) for h in (l, l+1)))
            U, V = Z*(l-gap)**2//l, Z*(l+1-gap)**2//(l+1)
            d, e = sf(U), sf(V)
            u0, v0 = root(U//d), root(V//e)
            check(gcd(U,V) == 1 and V-U == Q and d*e == D == sf(Z)*sf(W))
            ai, bi = root(Z*d//di), root(W*e//di)
            aj, bj = root(Z*e//dj), root(W*d//dj)
            check(ai*ai*di == Z*d and bi*bi*di == W*e)
            check(aj*aj*dj == Z*e and bj*bj*dj == W*d)
            third = e*(C*v0+S*d*u0)**2
            reflected = V+4*Z*gap
            found = []
            bound = isqrt(third//e) if old else 150
            for v in range(1, bound+1):
                a = e*v*v-Q
                if a < d:
                    continue
                u = isqrt(a//d)
                if d*u*u != a:
                    continue
                counts["solutions"] += 1
                counts["even_modulus"] += int(Q%2 == 0)
                counts["imprimitive"] += int(gcd(u,v) > 1)
                integral = []
                for sign in (1, -1):
                    Yi = F(di*(ai*u+sign*bi*v)**2, Q**2)
                    Yj = F(dj*(aj*v+sign*bj*u)**2, Q**2)
                    G = gcd(Q, v0*u-sign*u0*v)
                    check(Yj-Yi == 1 and Yi.denominator == Yj.denominator == (Q//G)**2)
                    check((G == Q) == (Yi.denominator == 1))
                    integral.append(Yi.denominator == 1)
                    if sign == 1 and (u,v) == (u0,v0):
                        check(Yi == l and Yj == l+1)
                if any(integral):
                    found.append(e*v*v)
                    check(gcd(u,v) == 1)
                    counts["aligned"] += 1
                else:
                    counts["both_nonintegral"] += 1
                # Independently expand the transformed squares.
                cross = 2*root(d*e*l*(l+1))*u*v
                zp = e*(l+1)*v*v + d*l*u*u - cross
                wp = e*l*v*v + d*(l+1)*u*u - cross
                check(zp-wp == Q and (zp-Z)%D == (wp-W)%D == 0)
                check(zp%sf(Z) == wp%sf(W) == 0)
                root(zp//sf(Z))
                root(wp//sf(W))
                check((zp == Z) == (e*v*v in (V, reflected)))
                if W < D and zp != Z:
                    check(zp >= Z+D and wp >= W+D)
                    counts["outside_window"] += 1
            if old:
                check(found == [V, reflected, third])
    if old:
        check(counts["pairs"] == 302 and counts["aligned"] == 906 and
              counts["both_nonintegral"] == 121)
    check(counts["imprimitive"] and counts["even_modulus"])
    print("PR 106 range" if old else "All indices, 3 <= l <= 70, v <= 150", dict(counts))


def valuation(n, p):
    check(n > 0)
    v = 0
    while n%p == 0:
        n //= p
        v += 1
    return v


def doubling():
    hits = jumps = 0
    for l in range(3, 90):
        for gap in range(1, l):
            R = F(gap*gap, l*(l+1))
            for h in (l, l+1):
                for p0 in sp.factorint(h):
                    p = int(p0)
                    if p == 2 or (R.numerator*R.denominator)%p == 0:
                        continue
                    v = valuation(h-gap, p)
                    check(2*v == valuation(h, p))
                    t = 4*l+2
                    f, g = 0, 1
                    for a in range(1, 13):
                        f, g = g, t*g-f
                        Yi = (trace(a, t)-2)//4
                        Yj, delta = Yi+1, gap*f
                        check(F(delta**2, Yi*Yj) == R and delta < Yi)
                        Y = Yi if h == l or a%2 == 0 else Yj
                        jump = valuation(a, p)
                        check(valuation(Y-delta,p) == v+jump)
                        check(valuation(Y,p) == 2*(v+jump))
                        hits += 1
                        jumps += int(jump > 0)
    check(jumps > 0)
    print("Odd doubled-prime transfers through powers 1 to 12:", hits, "| positive jumps:", jumps)


def overlaps():
    # A trace of +/-6 at r, +/-2 at s implies p divides P_{s/gcd(r,s)}.
    pell = [0, 2]
    for _ in range(2, 21):
        pell.append(6*pell[-1]-pell[-2])
    hits = 0
    for p0 in sp.primerange(5, 250):
        p = int(p0)
        for t in range(p):
            a, b = 2, t
            rs, ss = [], []
            for r in range(1, 21):
                a, b = b, (t*b-a)%p
                if a in (6%p, (-6)%p):
                    rs.append(r)
                if a in (2, p-2):
                    ss.append(r)
            for r in rs:
                for s in ss:
                    check(pell[s//gcd(r,s)]%p == 0, t,r,s,p)
                    hits += 1
    check(hits > 0)
    print("Residue overlaps for 5 <= p < 250 and indices <= 20:", hits)
    total = 0
    for i in range(1, 31):
        for j in range(1, 31):
            for k in range(1, 31):
                r = [i,j,k]
                q = [gcd(*(r[b]//gcd(r[a],r[b]) for b in range(3) if b != a)) for a in range(3)]
                for a in range(3):
                    u, v = q[(a+1)%3], q[(a+2)%3]
                    check(gcd(u,v) == 1 and r[a]%(u*v) == 0)
                total += 1
    print("GCD divisibility conditions for index triples:", total)


if __name__ == "__main__":
    coeffs()
    identities()
    lifts(28, True)
    lifts(70, False)
    doubling()
    overlaps()
    print("Finite checks only. No analytic input or matching triple certified.")
