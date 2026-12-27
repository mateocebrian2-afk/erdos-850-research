"""Exact algebra and bounded tests for the return argument. Python 3 + SymPy."""
from itertools import combinations, product
from math import gcd, prod

import sympy as sp

SHIFTS = (-1, 0, 1)
R, z = sp.symbols("R z")


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def forms(a, b):
    pm = b * R - a * z**2
    return (pm, pm - (b-a)*R*z, z**2-R, z-1, z-R)


def identities():
    m, n = sp.symbols("m n")
    for i, j in combinations(SHIFTS, 2):
        k = -i-j
        a, b = i-k, j-k
        d = b-a
        for h, l in [(a, b), (b, a)]:
            conic = (m-n)**2 - R*(m+h)*(m+l)
            check(sp.expand(conic.subs(n, -h) - (m+h)*((1-R)*m+h-R*l)) == 0)
            check(sp.expand(sp.discriminant(conic.subs(n, 0), m)
                            - R*(R*(h-l)**2+4*h*l)) == 0)
            check(sp.expand(sp.discriminant(conic.subs(m, 0), n)-4*R*h*l) == 0)
        pm, pn, q, li, lj = forms(a, b)
        upper, lower = pm/q, pn/q
        gap = upper-lower
        check(sp.cancel(gap/(upper+a)-z) == 0)
        check(sp.cancel(gap**2/((upper+a)*(upper+b))-R) == 0)
        check(sp.cancel((lower+a)**2/(upper+a)-d*R*li**2/q) == 0)
        check(sp.cancel((lower+b)**2/(upper+b)-d*lj**2/q) == 0)
        ratio = (lower+a)*(lower+b)/gap
        check(sp.cancel(ratio+d*li*lj/q) == 0)
        check(sp.cancel((1-R)*upper-(1+R)*lower-R*ratio-(a+b)*R) == 0)
    print("Reverse factors, discriminants, parametrization and (10): OK")


def optimization():
    s, v = sp.symbols("s v")
    rat = sp.Rational
    point = {s: rat(67, 97), v: rat(64, 97)}
    check(all(term.subs(point) > 0 for term in (2*s-1, s+v-1, s-v)))
    j0 = (1-s)**2+(s-v)**2
    f = rat(1, 8)+((2*s-1)**2+(s+v-1)**2)/16+j0/6
    g0 = j0+(1-v)**2/2
    h = sp.expand((12*f+g0)/13)
    check(sp.expand(52*h-(39*s**2-18*s*v-42*s+17*v**2-10*v+26)) == 0)
    check([sp.diff(h, t).subs(point) for t in (s, v)] == [0, 0])
    check(h.subs(point) == rat(795, 5044))
    check((12*rat(1, 3)+2)/13 == rat(6, 13))
    check(sp.expand(rat(3, 16)*(1+(2*s-1)**2)+(1-s)**2
                    - rat(33, 112)-rat(7, 4)*(s-rat(11, 14))**2) == 0)
    print("Convex certificate: point (67/97,64/97), gradient (0,0), value 795/5044")
    print("Coefficient of log T: 6/13. Older square completion: OK")


def finite_checks():
    # These identities require no matching assumption on the test inputs.
    total = centered = 0
    for N in range(3, 61):
        for M in range(N+1, 106):
            delta = M-N
            x = {h: N+h for h in SHIFTS}
            y = {h: M+h for h in SHIFTS}
            g = {h: gcd(x[h], y[h]) for h in SHIFTS}
            a = {h: x[h]//g[h] for h in SHIFTS}
            b = {h: y[h]//g[h] for h in SHIFTS}
            c = {h: g[h]//gcd(g[h], b[h]) for h in SHIFTS}
            f = {h: y[h]//gcd(x[h]**2, y[h]) for h in SHIFTS}
            T, rem = divmod(2*delta, prod(g.values()))
            check(rem == 0)
            for i, j in combinations(SHIFTS, 2):
                k, d = -i-j, j-i
                Z = f[i]*f[j]
                B, W = 4*Z, T**2*g[k]**2*c[i]*c[j]
                check(W*y[i]*y[j] == B*delta**2 and W % g[k] == 0)
                check((B-W)*b[k] == (B+W)*a[k]+2*T*c[i]*c[j]*a[i]*a[j]
                      +(i+j-2*k)*(W//g[k]))
                if k == 0:
                    K = gcd((B+W)*a[k], (B-W)*b[k])
                    check((B*B-W*W) % K == 0)
                    centered += 1
                r, rem = divmod(d*Z*delta**2, y[i]*y[j])
                check(rem == 0)
                for h, l in [(i, j), (j, i)]:
                    check(Z*x[h]**2 == y[h]*f[l]*c[h]*a[h]**2)
                    factor = (d*Z-r)*y[k]+d*Z*(h-k)-r*(l-k)
                    check(y[h]*factor % x[h] == 0)
                total += 1
    print("Integer identities:", total, "shifted cases,", centered, "centered gcd checks")


def monomials(a, b, e):
    """Map exponent tuples in the fixed order (Pm,Pn,Q,Li,Lj) to columns."""
    polys = forms(a, b)
    weights = (2, 2, 2, 1, 1)
    columns = {}
    for powers in product(*(range(1+e//w) for w in weights)):
        if sum(w*r for w, r in zip(weights, powers)) != e:
            continue
        poly = sp.Poly(prod(f**r for f, r in zip(polys, powers)), z)
        check(poly.degree() == e)
        columns[powers] = [sp.Poly(c, R, domain=sp.QQ) for c in poly.all_coeffs()]
    return columns


def minor_gcd(columns):
    rows = list(zip(*columns))
    result = sp.Poly(0, R, domain=sp.QQ)
    for (a, b, c), (d, e, f), (g, h, i) in combinations(rows, 3):
        det = a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
        result = result.gcd(det)
        if result.degree() == 0:
            break
    return result


def rank_checks():
    old = frozenset([(0,0,1,0,0), (0,0,0,2,0), (0,0,0,0,2)])
    extra = frozenset([(1,0,0,0,0), (0,1,0,0,0), (0,0,0,1,1)])
    total = 0
    for i, j in combinations(SHIFTS, 2):
        k = -i-j
        for e, expected in [(2, 13), (4, 70), (6, 176)]:
            cols = monomials(i-k, j-k, e)
            universal = set()
            count = 0
            for triple in combinations(cols, 3):
                if any(sum(r > 0 for r in row) > 1 for row in zip(*triple)):
                    continue
                count += 1
                common = minor_gcd([cols[t] for t in triple])
                if common.is_zero:
                    universal.add(frozenset(triple))
                else:
                    # Over QQ, ground_roots gives exactly the rational roots.
                    bad = [r for r in common.ground_roots() if 0 < r < 1]
                    check(not bad, i, j, e, triple, bad)
            wanted = set()
            if e == 2:
                wanted.add(old)
                if k == 0:
                    wanted.add(extra)
            check(count == expected and universal == wanted, i, j, e, count, universal)
            total += count
            print(f"i={i:2}, j={j:2}, degree={e}, triples={count:3}, "
                  f"universal={len(universal)}, exceptional rational R in (0,1)=0")
    check(total == 777)
    print("All 777 disjoint triples checked. Only Q,Li^2,Lj^2 and (k=0) Pm,Pn,Li*Lj.")


if __name__ == "__main__":
    identities()
    optimization()
    finite_checks()
    rank_checks()
