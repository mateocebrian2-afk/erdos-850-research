"""Finite sanity checks for gap-odd. Python 3.9+, standard library."""
from fractions import Fraction as Fr
from itertools import product, combinations
from math import gcd

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def jacobi(a, n):
    assert n > 0 and n % 2
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign *= -1
        if n % 4 == a % 4 == 3:
            sign *= -1
        a, n = n % a, a
    return sign if n == 1 else 0


def parities():
    # Exhaust odd units modulo 24 compatible with each entry's conditions.
    count = 0
    for k, s, A in product((-1, 1), (2, 3), (4, 5)):
        for row in 'CDEF':
            for n in range(1, 25, 2):
                mod8 = k if row == 'C' else -k
                if (n - mod8) % (4 if row == 'E' else 8):
                    continue
                if (n + k * ((-1)**s if row == 'E' else 1)) % 3:
                    continue
                t = 1 if row in 'CD' else 2
                bminus = int(jacobi(2**(A+2-t)*3*k, n) == -1)
                bplus = int(jacobi(-1, n) == -1) ^ bminus
                w = int((-1)**s * jacobi(2, n)**A == -1)
                table = ([(1, 1), (1, 0), (1-w, w), (1, 0)] if k == 1 else
                         [(1, 0), (0, 0), (w, w), (0, 0)])
                assert (bplus, bminus) == table['CDEF'.index(row)]
                count += 1
    assert count == 40
    print("Sign table, admissible residue checks:", count)


def even_case():
    assert [i for i in range(1, 24, 2) if jacobi(-6, i) == 1] == [1, 5, 7, 11]
    assert [i for i in range(1, 24, 2) if jacobi(-3, i) == 1] == [1, 7, 13, 19]
    assert {6*i*i % 7 for i in range(1, 7)} - {5, 6} == {3}
    count = 0
    for Q, G, L in product(range(1, 80, 2), (1, 3), (2, 4)):
        if gcd(Q, 80) != 1:
            continue
        z = 3**G * Q**L
        assert z % 8 == 3
        if (z+1)//4 % 4 != 1 or 2*z % 5 not in (1, 2):
            continue
        assert z % 16 == z % 5 == 3
        if L == 4:
            assert G == 1
        else:
            assert jacobi(2, Q) == jacobi(Q, 5) == (-1)**((G-1)//2)
        count += 1
    print("Even L, surviving (Q,G,L) classes modulo (80,4,4):", count)


def minor_gcd(a, b):
    return gcd(*(a[i]*b[j] - b[i]*a[j] for i, j in combinations(range(3), 2)))


def indices():
    rows = 0
    for G, A, v, d in product(range(1, 20, 2), range(1, 21),
                              range(1, 16), range(1, 20, 2)):
        L = v + 2*d
        s = gcd(A, d)
        u, t = (0, G, L), (A, G, L-d)
        expected = s*gcd(G, A*L//s)
        assert minor_gcd(u, t) == minor_gcd((2*A, G, v), t) == expected
        assert expected % gcd(G, L) == 0 and expected % 2 == 1
        rows += 1
    print("Endpoint indices in both orientations:", rows)
    rows = 0
    for R, w, a, b in product(range(2, 19), range(1, 18), range(1, 16), range(1, 16)):
        if w < R:
            assert minor_gcd((R, a, b), (w, 2*a, 2*b)) == (2*R-w)*gcd(a, b)
            rows += 1
    print("Exact center indices:", rows)


def traces():
    count = 0
    for k, U in product((-1, 1), range(3, 100, 6)):
        T = 2-4*k*U
        a, b = 2, T
        for j in range(1, 150):
            assert (b-2) % U == 0
            if j % 3:
                assert ((b-2)//U) % 3
            a, b = b, T*b-a
            count += 1
    print("Trace congruence checks:", count)


def odd_power_cases():
    # If both rises are even, P = ell and the fall must be odd.
    survivors = set()
    for k, P, s, a, z in product((-1, 1), (1, 7), (2, 3), (2, 3), (1, 3)):
        if (a+1) % 2 == 0 or (2**s*P**a+k) % 3:
            continue
        if (P**(a+1)*z*z+k) % 4:
            continue
        if k == -1:
            assert s % 2 == a % 2 == 0
            B = 2**(s//2)*P**(a//2)
            assert gcd(B-1, B+1) == 1
        else:
            survivors.add((P, s % 2, a % 2))
    assert survivors == {(7, 1, 0)}
    print("Both rises even after the factorization test: k=1, P=7 mod 12, s odd, a even")


def margins():
    # Rational upper bounds via log(a) = 2 atanh((a-1)/(a+1)).
    def upper(a):
        u = Fr(a-1, a+1)
        return (2*sum(u**(2*i+1)/(2*i+1) for i in range(12))
                + 2*u**25/(25*(1-u*u)))
    assert Fr(300, 97)+Fr(1, 404) < Fr(31, 10)
    assert (Fr(31, 10)+Fr(1, 101))*upper(2)+3*upper(3) < Fr(11, 2)
    assert Fr(1, 4)+Fr(11, 50) == Fr(47, 100) < Fr(49, 100)
    assert Fr(92, 100)*Fr(100, 101) > Fr(1, 100)+Fr(19, 120000)
    assert min(Fr(16, 100)+(Fr(46, 100)-Fr(1, 2))*x for x in (0, 1)) == Fr(3, 25)
    print("Resultant and interpolation margins: OK")


if __name__ == "__main__":
    parities()
    even_case()
    indices()
    traces()
    odd_power_cases()
    margins()
    print("Finite checks passed. Asymptotic deductions require proof review.")
