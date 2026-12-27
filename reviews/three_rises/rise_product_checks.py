"""Independent spot checks for RISE_PRODUCT.md (review, 27 December 2026).

Not derived from check_rise_product.py. Valuations come from sympy.factorint,
not from gcd identities, and the starts are much larger (N up to 10^6).
The effective inequality (1) and the divisibilities (3)-(4) do not need
matching supports, except that 2A = t forces M = N^3, so random pairs test
every algebraic step except that one exclusion.

    python3 rise_product_checks.py > rise_product_checks.out
"""
from fractions import Fraction as Q
from math import gcd, prod
import random
import sympy as sp

random.seed(20261227)


def val(n):
    return sp.factorint(n)


def one(N, M, stats):
    X = (N - 1, N, N + 1)
    Y = (M - 1, M, M + 1)
    fx = [val(x) for x in X]
    fy = [val(y) for y in Y]
    g = [gcd(x, y) for x, y in zip(X, Y)]
    a = [x // z for x, z in zip(X, g)]
    b = [y // z for y, z in zip(Y, g)]
    u = [gcd(z, k) for z, k in zip(g, b)]
    c = [z // w for z, w in zip(g, u)]
    G, A, C = prod(g), prod(a), prod(c)
    U, v = u[0] * u[2], u[1]
    t, rem = divmod(2 * (M - N), G)
    assert rem == 0 and t > 0
    assert gcd(u[0], u[1]) == gcd(u[1], u[2]) == gcd(u[0], u[2]) == 1
    assert A * G == N**3 - N
    # The normalisation identity, then (3) and (4).
    for i in range(3):
        others = [l for l in range(3) if l != i]
        assert 2 * b[i] * prod(a[l] for l in others) == 2 * A + t * prod(X[l] for l in others)
    assert (2 * (A + t)) % U == 0 and (2 * A - t) % v == 0
    E = (2 * A - t) ** 2 - 9 * t * t * N * N
    assert E % (U * v * v) == 0
    if 2 * A - t == 0:
        assert M == N**3
        stats["cubic"] += 1
        return
    assert E != 0
    # F_2 from valuations, and (5).
    F2 = 1
    for i in range(3):
        for p, s in fy[i].items():
            r = fx[i].get(p, 0)
            F2 *= p ** max(s - 2 * r, 0)
    assert F2 * G * G == (M**3 - M) * C and 4 * F2 > M * C * t * t
    branch = 0 if A <= t else (1 if A <= t * N else 2)
    stats["branch"][branch] += 1
    for K in (Q(1), Q(2), Q(5, 2), Q(3), Q(7, 2), Q(10)):
        # D_K^q as an integer, from valuations.
        q = K.denominator
        Dq = 1
        for i in range(3):
            for p, r in fx[i].items():
                s = fy[i].get(p, 0)
                Dq *= p ** max(q * r - K.numerator * s, 0)
        mK = max(5 * K + 1, 8 * (K - 1))
        mq = mK * q  # integer
        assert mq.denominator == 1
        mq = int(mq)
        # A <= D_K C^(K-1), raised to the power q.
        assert A**q <= Dq * C ** (K.numerator - q)
        # M^4 <= 36864 D_K^8 (C t^2)^(m_K), raised to the power q.
        assert M ** (4 * q) <= 36864**q * Dq**8 * (C * t * t) ** mq
        # (1): F_2 D_K^(8/m_K) > M^(1+4/m_K)/24, raised to the power m_K q.
        assert (24 * F2) ** mq * Dq**8 > M ** (mq + 4 * q)
    stats["pairs"] += 1


def main():
    stats = {"pairs": 0, "cubic": 0, "branch": [0, 0, 0]}
    for _ in range(4000):
        N = random.randrange(3, 10**6)
        mode = random.random()
        if mode < 0.4:
            M = N + random.randrange(1, 10**6)
        elif mode < 0.8:
            M = N + random.randrange(1, N * N)
        else:  # gaps sharing large factors with N^3-N, so that U and v are large
            g = random.choice([N - 1, N, N + 1]) * random.randrange(1, 50)
            M = N + g
        one(N, M, stats)
    for _ in range(1000):  # heights near N^3, where the branch A <= t occurs
        N = random.randrange(3, 10**4)
        M = random.randrange((N**3 + N) // 2, 3 * N**3)
        one(N, M, stats)
    for N in range(3, 60):
        one(N, N**3, stats)
    assert min(stats["branch"]) > 0 and stats["cubic"] > 0
    print("pairs", stats["pairs"], "branches", stats["branch"], "cubic centres", stats["cubic"])
    # Section 4: the constant identity and the tangent bound, exactly in sympy.
    K, L, b = sp.symbols("K L b", positive=True)
    w = sp.sqrt(K * L)
    lam, z = (1 + w) / 2, 1 / K
    assert sp.simplify(z * (1 - lam) + (L - z) / (4 * lam)) == 0
    assert sp.expand((1 - lam + (2 * lam - 1) * (1 - b)) - (b - lam * b**2) - lam * (b - 1) ** 2) == 0
    # (s-2r)_+ <= (1-2/L)s + (2/L)(s-Lr)_+ on a grid.
    for Lv in (Q(2), Q(9, 4), Q(3), Q(18, 5)):
        for r in range(0, 30):
            for s in range(0, 120):
                assert max(s - 2 * r, 0) <= (1 - 2 / Lv) * s + (2 / Lv) * max(s - Lv * r, 0)
    # m_K arithmetic quoted in the note.
    m52 = max(5 * Q(5, 2) + 1, 8 * Q(3, 2))
    assert m52 == Q(27, 2) and 8 / m52 == Q(16, 27) and 1 + 4 / m52 == Q(35, 27)
    assert max(5 * 3 + 1, 8 * 2) == 16
    assert 2 * m52 / (m52 - 2) == Q(54, 23)
    assert 4 * 36864 ** (1 / 6) < 24
    print("section 4 identities, the L-interpolation inequality and the quoted constants passed")


if __name__ == "__main__":
    main()
