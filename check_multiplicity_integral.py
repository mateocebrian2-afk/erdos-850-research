"""Reproducible consistency checks for MULTIPLICITY_INTEGRAL.md."""
from fractions import Fraction as F
from itertools import product
from math import gcd
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def check_polygons():
    # Build lower boundary from right to left, independently of area formula.
    z = [F(1, 3), F(1), F(5, 3), F(3)]
    count = 0
    for drops in product(range(4), repeat=len(z)):
        x, y = sum(a * b for a, b in zip(z, drops)), F(0)
        vertices = [(x, y)]
        twice_area = F(0)
        for a, b in reversed(list(zip(z, drops))):
            nx, ny = x - a*b, y + b
            twice_area += x*ny - nx*y
            x, y = nx, ny
            vertices.append((x, y))
        assert x == 0
        step_area = sum((a - lo)*sum(drops[j:])**2
                        for j, (lo, a) in enumerate(zip([0]+z, z)))
        assert twice_area == step_area
        for r, s in product(range(1, 10), repeat=2):
            assert min(r*x+s*y for x, y in vertices) == sum(
                b*min(a*r, s) for a, b in zip(z, drops))
            count += 1
    print("polygons and supporting directions:", count)


def check_lattice():
    # One unit segment weight at each of z=1/3 and z=3.
    # Polygon vertices (10/3,0),(1/3,1),(0,2). Dilation 3k.
    # Count by disjoint rows, then by direct inequalities; Pick's formula
    # excludes the sloping edges (including their axis endpoints).
    for k in range(1, 33):
        counted = sum(1 for x in range(10*k+1) for y in range(6*k+1)
                      if 3*x+y < 6*k or x+3*y < 10*k)
        rows = sum(max(10*k-3*y, (6*k-y+2)//3) for y in range(6*k))
        assert counted == rows == 18*k*k + 6*k
    print("lattice dilations:", k)


def check_sums():
    cases = 0
    for r, s in product(range(1, 13), repeat=2):
        if r <= 3*s and s <= 3*r:
            h = 4*min(r, s)-r-s
            assert h == 3*r-s-4*max(r-s, 0) >= 0
        if r <= 3*s:
            assert 3*min(r, s)-r == min(2*r, 3*s-r) >= 0
        for u, v in product(range(1, 9), repeat=2):
            # Two primes, with formal log weights 2 and 5.
            a, b = F(s, r), F(v, u)
            area = min(a, b)*(2*r+5*u)**2
            area += max(a-b, 0)*(2*r)**2 + max(b-a, 0)*(5*u)**2
            assert area == 4*r*s + 20*min(r*v, s*u) + 25*u*v
            cases += 1
    print("two-prime integrals:", cases)
    for n in range(2, 10001):
        assert gcd(n-1, n+1) in (1, 2)
    print("endpoint overlaps:", n-1)


def check_algebra():
    t, w, K, L = sp.symbols("t w K L", positive=True)
    third = sp.Rational(1, 3)
    central = third + (w-third)**2/(1-third) + (t-w)**2/2
    assert sp.simplify(central + 2*third - t -
                       3*(t-5*third)**2/8 - (4*w-1-t)**2/8) == 0
    lower = 1/K + (t-1/K)**2/(L-1/K)
    assert sp.simplify((3*lower-t)*(K*L-1) -
                       (3*K*t**2 - (K*L+5)*t + 3*L)) == 0
    u = sp.symbols("u", positive=True)
    assert sp.expand((u-1)*(u-5) - (u**2+5-6*u)) == 0
    print("symbolic identities: 3")


if __name__ == "__main__":
    check_polygons()
    check_lattice()
    check_sums()
    check_algebra()
