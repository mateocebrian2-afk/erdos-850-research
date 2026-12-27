"""Checks for CUBE_STRUCTURE.md.  Python 3 with SymPy, assertions enabled.

For every n <= 10^6 with R(n) < C n, C = 20, the general form of the theorem
(2 replaced by 2C in item 1) is checked directly from factorisations:
  1. rho_a^3 < 2C m_a, rho_a rho_b^2 < 2C m_b, (rho_a rho_b)^2 < (2Cn)^(4/3);
  4. the radical of m_a m_b |m_a - m_b| divides 2 rho_a rho_b.
Items 2 and 3 use C = 1 and are vacuous here; their arithmetic core is
checked on all m <= 10^6: kappa(m) = rad(m)^3/m, kappa >= 1 if all
exponents are <= 3, with equality exactly for cubes, and rad(m)^2/m = alpha/gamma
for fourth-power-free m.  Finally the quality bound of Section 3.
"""
from fractions import Fraction as Q
from math import log, prod
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")

LIM = 10**6
C = 20


def rad(m):
    return prod(sp.primefactors(m)) if m > 1 else 1


# radicals by sieve
rr = [1] * (LIM + 3)
isp = [True] * (LIM + 3)
for p in range(2, LIM + 3):
    if isp[p]:
        for k in range(p, LIM + 3, p):
            rr[k] *= p
            if k > p:
                isp[k] = False

hits = 0
for n in range(1, LIM + 1):
    g = 2 if n % 2 == 0 else 1
    R = rr[n] * rr[n + 1] * rr[n + 2] // g
    if R >= C * n:
        continue
    hits += 1
    mem = sorted((rr[m], m) for m in (n, n + 1, n + 2))
    (ra, ma), (rb, mb), _ = mem
    assert ra**3 < 2 * C * ma
    assert ra * rb**2 < 2 * C * mb
    assert (ra * rb) ** 6 < (2 * C * n) ** 4
    assert (2 * ra * rb) % rad(ma * mb * abs(ma - mb)) == 0
print("C=20, n<=10^6: items 1 and 4 hold at all", hits, "starts with R(n)<20n")

cubes = 0
for m in range(1, LIM + 1):
    f = sp.factorint(m)
    kappa = Q(rr[m] ** 3, m)
    assert kappa == prod(Q(p) ** (3 - e) for p, e in f.items())
    if all(e <= 3 for e in f.values()):
        assert kappa >= 1
        assert (kappa == 1) == all(e == 3 for e in f.values())
        cubes += kappa == 1
        alpha = prod(p for p, e in f.items() if e == 1)
        gamma = prod(p for p, e in f.items() if e == 3)
        assert Q(rr[m] ** 2, m) == Q(alpha, gamma)
print("m<=10^6: kappa identity, kappa>=1 and the cube case checked;", cubes, "fourth-power-free cubes")

n = 4 * 10**18
q = log(n / 2) / (log(2) + 2 / 3 * log(2 * n))
assert q > 1.41
print("quality bound at n=4e18: %.4f" % q)
