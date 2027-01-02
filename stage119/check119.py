#!/usr/bin/env python3
"""Independent finite tests for Stage 119. Standard library only."""
from itertools import product
from math import gcd, prod
from fractions import Fraction


def factor(n):
    f = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = 1
    return f


def primes(n):
    return [p for p in range(2, n+1) if factor(p) == {p: 1}]


def Q(A, B, D, x, y):
    return (x-y)**2 + A*x + B*y + D


def mirror(A, B, D, s, t, d):
    U, V, L = d*d-B*d+D, d*d+A*d+D, -(A+B)
    return L*L*(s*V-t*U)**2 + A*L*s*U*V**2 + B*L*t*V*U**2 + D*(U*V)**2


def check_conics():
    count = 0
    for p in primes(47)[2:]:
        for u, v in product(range(1, min(6, p)), repeat=2):
            for A, B, D in ((-2*u, u, u*v), (-2*u, -2*u, 4*u*v)):
                L = -(A+B)
                for s,t in ((1,1),(3,2),(4,1),(1,4)):
                    roots = []
                    for d in range(p):
                        x = (d*d-B*d+D)*pow(L,-1,p) % p
                        y = (d*d+A*d+D)*pow(L,-1,p) % p
                        assert (x-y) % p == d and Q(A,B,D,x,y) % p == 0
                        f = mirror(A,B,D,s,t,d) % p
                        if x*y % p:
                            assert f == L**4*x*x*y*y*Q(A,B,D,s*pow(x,-1,p),t*pow(y,-1,p)) % p
                        if not f:
                            roots.append(d)
                        count += 1
                    assert len(roots) <= 8
                for X in range(p):
                    x, b, y = u*X*(X+1)+v, u*(X*X-1)+v, u*X*(X-1)+v
                    assert x+y == 2*b+2*u and x*y == b*b+u*b+u*v
                    assert all(Q(-2*u,u,u*v,a,b) == 0 for a in (x,y))
                    assert Q(-2*u,-2*u,4*u*v,x,y) == 0
    print("Conic and degree-eight polynomial evaluations:", count)


def check_digits():
    count = lifts = 0
    for r in primes(15000):
        if r < 11:
            continue
        fac = factor(r-1)
        for N in (1, 2, 4, 5, 6, 9, 25, 30, 42, 60):
            if (r-1) % N:
                continue
            g = factor(N)
            # Favorable primes of GLOBAL119 with T = {2,3}.
            if any(fac[q] != g[q] for q in g):
                continue
            if (3 not in g and 3 in fac) or any(t > 1 for q,t in fac.items() if q not in g):
                continue
            R = prod(q for q in fac if q not in g and q != 2)
            K = 2*N
            assert K*R % (r-1) == 0
            for b0,b1 in ((-7,1),(2,-5),(11,6)):
                A = C = U = 7
                for s,b in ((2,b0),(5,b1)):
                    residue = b*pow(6,-1,R) % R
                    e = (residue + (b*b+13*s)*R) % (r-1)
                    assert (6*e-b) % R == 0
                    A = A*pow(s,e,r) % r
                    C = C*pow(s,e % N,r) % r
                    U = U*pow(s,b,r) % r
                    count += 1
                assert pow(A*pow(C,-1,r), (r-1)//N, r) == 1
                assert pow(A,6*K,r) == pow(7**5*U,K,r)
                lifts += 1
    print("First-digit congruences:", count, "joint power and coset tests:", lifts)


def check_descent():
    # Test the valuation inequality whenever a signed solution has the
    # required divisibility on its two complementary rows.
    bases = (3, 5, 7)
    success = 0
    for a in product((1,2,3,5,7), repeat=3):
        for e in product(range(-1,4), repeat=3):
            terms = [a[i]*Fraction(bases[i])**e[i] for i in range(3)]
            u = (terms[0]+terms[2]-2*terms[1])/2
            if u <= 0 or u.denominator != 1:
                continue
            for i,q in enumerate(bases):
                coeff = (1,-2,1)
                other = 2*u-sum(coeff[j]*terms[j] for j in range(3) if j != i)
                assert gcd(q,other.denominator) == 1
                for h in range(1,6):
                    if other.numerator % q**h == 0:
                        assert h <= factor(2*a[i]).get(q,0)+max(e[i],0)
                        success += 1
    assert success > 0
    print("Complementary-row valuation tests:", success)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    check_conics()
    check_digits()
    check_descent()
    print("PASS")

