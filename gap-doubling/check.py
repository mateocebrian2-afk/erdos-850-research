"""Arithmetic checks for the three notes. Run with assertions enabled."""
from itertools import product
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def primes(n):
    return [p for p in range(2, n+1)
            if all(p % d for d in range(2, isqrt(p)+1))]


def val(a, p):
    assert a != 0
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def center():
    counts = [0, 0]
    qs = primes(160)[1:]
    for P, D in product(qs, range(1, 150)):
        F = P**D
        for sign, k in enumerate((-1, 1)):
            s = val(F-k, 2)
            if s < 3:
                continue
            if k == -1:
                assert D % 2 and (P+1) % (1 << s) == 0
            else:
                assert (1 << s) <= (P+1)*(1 << val(D, 2))
            for q in qs:
                if (F+k) % q:
                    continue
                if k == 1:
                    assert val(q-1, 2) > val(D, 2)
                assert 2*(1 << s) <= (P+1)*(q-1)
                assert 4*q*q*P > 6*q*(1 << s)
                counts[sign] += 1
    assert min(counts) > 0
    print("opposite congruences, k=-1 and k=1", *counts)
    count = 0
    for q, L, k in product(qs, range(1, 100, 2), (-1, 1)):
        assert val(q**L-k, 2) == val(q-k, 2)
        assert 4*q >= 3*(q+1) and 2*q*q > q+1
        count += 1
    print("odd exponent lifting", count)
    for k, e, q in product((-1, 1), range(2), range(1, 8, 2)):
        if (3**e*q**2-k) % 8 == 0:
            assert k == 1 and e == 0
    print("even exponent residue test OK")


def parity():
    count = 0
    for mask in product(range(2), repeat=6):
        X, Y = mask[::2], mask[1::2]
        rank_two = any((X[i]*Y[j]-X[j]*Y[i]) % 2
                       for i in range(3) for j in range(i))
        assert rank_two == (any(X) and any(Y) and X != Y)
        if rank_two:
            count += 1
            if Y[1:] == (0, 0):
                assert Y[0] and any(X[1:])
    assert count == 42
    print("binary 3 by 2 matrices 64, full rank", count)


def trace(t, a):
    p, q = 2, t
    for _ in range(a):
        p, q = q, t*q-p
    return p


def short(t, ell):
    return 1+sum(trace(t, a) for a in range(1, (ell+1)//2))


def indices():
    rows = 0
    for ell, t in product([p for p in primes(157) if p >= 5], range(3, 25)):
        for y in (t, -t):
            z = short(y, ell)
            assert trace(y, ell)-2 == (y-2)*z*z
            assert gcd(z, 6) == 1
            assert ell % gcd(y-2, z) == 0
            rows += 1
    print("signed trace and short factors", rows)
    # Evaluation at V=delta and reduction modulo monic f has pivots
    # 1,...,U^(ell-1). In the kernel, highest V-degree first, the other
    # pivots come from V-delta and then from the leading term of f.
    for ell in (101, 103, 107, 151):
        all_cols = set(product(range(10*ell), range(11)))
        f_piv = {(a+ell, 0) for a in range(9*ell)}
        v_piv = {(a, b+1) for a, b in product(range(10*ell), range(10))}
        piv = f_piv | v_piv
        assert piv <= all_cols and len(piv) == 109*ell
        assert all_cols - piv == {(a, 0) for a in range(ell)}
        # Coefficients in units of x/1000.
        original = 10*sum(b for a, b in all_cols)
        lost = ell*(10000+10*1010)
        scaling = len(piv)*(100-485)
        coefficient = original+lost+scaling
        assert coefficient == -16365*ell < -20100
        print("degree, ambient, kernel, coefficient times 1000",
              ell, len(all_cols), len(piv), coefficient)


def powers():
    count = 0
    for a, d, k in product(range(2, 72), (5, 7, 11, 25, 53, 101), (-1, 1)):
        C, E = a-k, a**d-k
        assert E % C == 0 and E > 0
        assert gcd(E//C, 6) == 1
        for P in primes(73):
            if C % P == 0:
                assert val(E, P) == val(C, P) + val(d, P)
        # Compare pair products after removing the square from a^(d-1).
        assert (a**((d-1)//2))**2 * (E//C) * (a*C) == a**d*E
        count += 1
    assert 306 + 2*10 < 330 and 2*205 > 334
    print("odd-power factor and valuation tests", count)


if __name__ == "__main__":
    center()
    parity()
    indices()
    powers()
