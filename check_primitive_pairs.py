"""Exact checks for PRIMITIVE_PAIRS.md. Run with Python 3 and SymPy."""
from fractions import Fraction as F
from math import comb
from sympy import Poly, Rational, binomial, symbols

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

N = 2**27
n, d, x = symbols("n d x")


def pade(s, a):
    return Poly(sum(binomial(s+a, h)*comb(2*s-h, s)*x**h
                    for h in range(s+1)), x)


def form(poly, scale):
    return Poly(sum(scale*poly.nth(i)*d**i*n**(poly.degree()-i)
                    for i in range(poly.degree()+1)), n, d, domain="ZZ")


def coincidences():
    rows = [(3, 1, 1, Rational(3, 2), 1, 1, 2, 1),
            (3, 1, 2, 9, 5, 4, 756, 2),
            (3, 1, 3, Rational(81, 20), 2, 7, 162, 3),
            (5, 2, 1, 5, 3, 4, 14000, 4)]
    prev = {}
    for k, j, s, c, l, h, w, e in rows:
        a = Rational(j, k)
        p, q = (form(pade(s, t), c) for t in (a, -a))
        assert q.eval(n, 0).as_expr() == l*d**s
        assert p.as_expr().subs(n, -d).expand() == (-1)**s*l*d**s
        p0, q0 = prev.get((k, j), (1, 1))
        assert (p*q0-q*p0).as_expr() == h*d**(2*s-1)
        prev[k, j] = p, q
        diff = Poly((n+d)**j, n, d)*q**k - Poly(n**j, n, d)*p**k
        assert diff.degree(n) == e and diff.coeff_monomial(n**e*d**(2*s+1)) == w
        assert min(diff.coeffs()) > 0
        for gap in (1, 2):
            cap = gap**(j+1)*(l*gap**s)**(2*k)*(h*gap**(2*s-1))**k
            assert w*gap**(2*s+1)*N**e > cap
        print("k, j, s =", (k, j, s), " U-V =", diff.as_expr())


def constants():
    # 0.69 < log 2 < 0.70, using the atanh series and a geometric tail.
    partial = sum(F(2, (2*i+1)*3**(2*i+1)) for i in range(5))
    assert F(69, 100) < partial < partial+F(2, 3**11)*F(9, 8) < F(7, 10)
    # log(n+2) < log n + 2/n and log B > log n - log 2.
    low = 26*F(69, 100)
    assert 1+F(2, N)/low < F(101, 100)
    assert 1+(F(14, 10)+F(2, N))/low < F(11, 10)
    assert F(2434, 100)*F(101, 100) < 25
    assert 25 < 56*(1-F(11, 20))
    assert 56*21**2 < 25000 and 50000 < 2**16
    assert 25000*(27*F(7, 10)+F(2, N)) < F(N, 250)
    assert F(N**3, 8*(N+2)) > F(N**2, 9)
    assert F(9*(N+2), N**2) < F(1, 1000)
    assert F(8, 6)*(1+F(2, N)) < F(135, 100)
    small = F(135, 3600)+F(8, 9)*F(1001, 1000)**5
    assert small < 1
    print("Cubic order 1, upper bound for determinant =", small)
    margins = [F(N, 18**2*27), F(N, 30**4*45),
               F(N, 16*18**2*27**2), F(N**2, 16*18**6*27**5),
               F(N, 129600), F(N, 5760), F(N, 2*8**3*(9*7)**2)]
    assert min(margins) > 1
    print("Minimum among coarse growth and base-case ratios =", min(margins))
    assert F(69, 100)**2/2 > F(1, 5)
    assert 25*F(101, 100)**2*F(12, 10)**2 < 37
    assert F(N, 5)-2 > 37*(27*F(7, 10))**4


def identities():
    count = 0
    for k in (3, 5, 7, 11, 13):
        for j in range(1, (k+1)//2):
            a = Rational(j, k)
            p0 = q0 = Poly(1, x, domain="QQ")
            for s in range(1, 11):
                p, q = pade(s, a), pade(s, -a)
                scale = k**(s+s//(k-1))
                assert all((u*scale).is_Integer for u in p.all_coeffs()+q.all_coeffs())
                for y, t in ((p, a), (q, -a)):
                    ode = (Poly(x*(1+x), x)*y.diff().diff() +
                           Poly(-2*s+(1-2*s-t)*x, x)*y.diff() + y.mul_ground(s*(s+t)))
                    assert ode.is_zero
                wr = Poly(1+x, x)*(p.diff()*q-p*q.diff())-(p*q).mul_ground(a)
                assert wr.as_expr() == -a*p.LC()*q.LC()*x**(2*s)
                assert (p*q0-q*p0).monoms() == [(2*s-1,)]
                p0, q0 = p, q
                count += 1
    print("Padé consistency checks =", count)
    t0, t1 = Poly(1, x), Poly(x, x)
    ts = [t0, t1]
    for _ in range(2, 52):
        ts.append(Poly(2*x, x)*ts[-1]-ts[-2])
    for ell in range(3, 52, 2):
        w = t0+2*sum(ts[1:(ell+1)//2])
        assert ts[ell]-1 == (t1-1)*w**2
        assert 12*w.diff().eval(1) == ell*(ell**2-1)
    print("Chebyshev consistency checks = 25")


if __name__ == "__main__":
    coincidences()
    constants()
    identities()
    print("All checks passed.")
