"""Exact arithmetic checks for COMMON_GAP.md and GAP_COUNT.md.

Run under Python 3 with SymPy and assertions enabled. These are checks on
the proofs, not a search certificate for the underlying open problem.
"""
from itertools import combinations_with_replacement
from math import gcd, comb, prod
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def local():
    # Test the gap formulas on all pairs in the box, including nonmatches.
    # Exclude zero neighbor obstructions only for tests that use them.
    cases = tests = zeros = 0
    for N in range(11, 251):
        for M in range(N + 1, 551):
            X = (N - 1, N, N + 1)
            Y = (M - 1, M, M + 1)
            g = [gcd(x, y) for x, y in zip(X, Y)]
            a = [x // h for x, h in zip(X, g)]
            b = [y // h for y, h in zip(Y, g)]
            D = [x // gcd(x, y*y) for x, y in zip(X, Y)]
            t, rem = divmod(2*(M-N), prod(g))
            assert t > 0 and not rem
            assert 2*b[0]*a[1]*a[2] == 2*prod(a) + t*N*(N+1)
            cases += 1
            for i, (x, y) in enumerate(zip(X, Y)):
                j, k = (i+1) % 3, (i+2) % 3
                H, F = x*x // gcd(x*x, y), y // gcd(x*x, y)
                Q = x // gcd(g[i], b[i])
                P = g[j]*g[k]
                assert x*F == Q*b[i]
                assert H == a[i]*Q and Q*Q >= H
                assert t*P*Q == 2*(x*F-H)
                assert P*P*D[j]*D[k] >= X[j]*X[k]
                coeff = [(l-i)*(H+(l-i)*F) for l in (j, k)]
                assert coeff[0] % g[j] == coeff[1] % g[k] == 0
                if 0 in coeff or H == F:
                    zeros += 1
                    continue
                assert P <= 2*(H+2*F)**2
                z = D[j]*D[k]
                lhs = 16**5 * F**8 * z**5
                assert lhs > min(x*x*t**8, x**4)
                if H >= F:
                    assert P**5*t**4 < 288*(x*F)**4
                    assert lhs > x*x*t**8
                if F == 1:
                    assert z > t*t
                tests += 1
    assert (16*72)**5 > 288**2 * 100**5
    assert 16**5 * 72**2 > (324*100)**2
    print("Pairs in box:", cases, "position tests:", tests, "skipped zero or square cases:", zeros)


def thresholds():
    x = 10**8
    assert 1000*(x-1)*(x-2) > 999*x*x
    assert 999*1000**2 > 2000*702**2
    assert x**7 > 1000**17 and x**2 > 1000**5
    assert 999**34 * 7**17 * x > 2000**34 * 5**17
    assert 999**40 * 7**25 * x**2 > 2000**40 * 10**25
    print("Multiplicity thresholds: 17/7 and 5/2 checked at x = 10^8")


def pell():
    count = 0
    for q in range(2, 201):
        D = q*q+1
        X, Z = 1, 0
        for m in range(1, 62):
            X, Z = q*X + D*Z, X + q*Z
            if m % 2:
                assert X*X - D*Z*Z == -1 and Z % q == 1
                S = sum(comb(m, 2*j+1)*q**(2*j)*D**((m-1)//2-j)
                        for j in range((m+1)//2))
                assert X == q*S
                assert S == 1 if m == 1 else S > m
                # q**m contains the entire part of m supported on q.
                assert gcd(S, q**m) == gcd(m, q**m)
                count += 1
    assert [9*2**s - 8 for s in (1, 2)] == [10, 28]
    print("Pell odd powers:", count)


def counts():
    E, C2, C3, C4, delta, d, W, c = sp.symbols("E C2 C3 C4 delta d W c")
    A, B = 1-E, 1-3*E
    alpha = E-A/4
    W2, W3, W4 = B-C2, B-C3, B-C4
    identity = W2+2*W3+3*W4 - (1+E+delta+d)
    assert sp.expand(identity-(5-19*E-delta-d-C2-2*C3-3*C4)) == 0
    q_min = 12*E-3+delta+d+C3+2*C4
    assert sp.expand(E-(A-W2-W3-W4)-q_min-identity) == 0
    assert sp.expand(B-C4-2*q_min-(7-27*E-5*C4-2*d-2*C3-2*delta)) == 0
    assert sp.expand(B-C4-q_min-(4-15*E-3*C4-d-C3-delta)) == 0
    margin = (A-d)-(2*A-7*W+C2+2*C3)-9*(E-W)
    lower = 10-37*E-13*C4-sp.Rational(16, 3)*d+delta
    assert sp.expand(margin-lower-16*(W-B+C4+d/3)-identity) == 0
    assert sp.expand(1-c-W2-W3-W4-(3-10*E-c-delta-d-C3-2*C4)+identity) == 0
    lo, hi = sp.Rational(1, 4), sp.Rational(13, 50)
    # Strict positivity throughout the open interval by linearity.
    expressions = (
        E-B, 12*alpha-A, E-3*A/10, E-A/10-sp.Rational(7, 40),
        sp.Rational(13, 40)-(E+B-sp.Rational(7, 40)),
        3*sp.Rational(7, 40)-(1-2*E), 12*E-3, 10*E-2,
        10-37*E-sp.Rational(8, 3)*(7-27*E),
        10-37*E+A-sp.Rational(16, 3)*(4-15*E),
        alpha-E/4, 4*E-1, 3*E-A)
    for f in expressions:
        assert sp.degree(f, E) <= 1
        endpoints = [f.subs(E, p) for p in (lo, hi)]
        assert min(endpoints) >= 0 and max(endpoints) > 0
    print("Counting identities: 6, affine sign tests:", len(expressions))


def partition():
    # Exercise Section 4.2 with integer weights in place of scaled logarithms.
    count = [0, 0, 0]
    for E in range(4, 21):
        for y in range(1, (E-1)//3+1):
            bound = min(E//2, E-2*y)
            for size in range(3, 9):
                for v in combinations_with_replacement(range(1, bound+1), size):
                    if sum(v) != E+y:
                        continue
                    a = list(v)
                    if 4*y <= E or max(v) >= y:
                        count[int(4*y > E)] += 1
                        for _ in range(2):
                            z = 0
                            while z < y:
                                z += a.pop()
                        assert sum(a) >= y
                    else:
                        count[2] += 1
                        while sum(a[:2]) < y:
                            a = sorted([a[0]+a[1]] + a[2:])
                        assert len(a) >= 5 and a[0]+a[1] >= y
    assert min(count) > 0
    print("Smaller-member partition tests by case:", count)


if __name__ == "__main__":
    local()
    thresholds()
    pell()
    counts()
    partition()
    print("All checks passed.")
