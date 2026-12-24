"""Lattice reduction for a fixed set S of changing primes (LATTICE_REDUCTION.md).

For a pair x < y put r_i = (y+i)/(x+i). The primes whose exponent changes at offset i form E_i, and
r_i is an E_i-unit; S = E_0 ∪ E_1 ∪ E_2. The pure S-unit form
    Lambda_Q = log(r_0 r_2 / r_1^2) = sum_{p in S} c_p log p
satisfies 0 < Lambda_Q < 1/(x(x+2)) and |c_p| <= 2H/log 2, where H = log(y+2).

Stage 1 (lattice): a rigorous lower bound |Lambda_Q| >= lam for all nonzero c with |c_p| <= X0 gives
x(x+2) < 1/lam, hence a bound on L = log(x+2).
Stage 2 (Matveev, CHANGING_PRIMES.md): H < log 6 + L * C * (1 + log(3H)), with
C = 1.4 * 30^(f+4) * (f+1)^4.5 * prod_{p in S} log p.
The two stages are iterated from the explicit bound H < (12 C log(12 e C))^2.

Lattice lemma used (standard): the lattice has basis columns (e_i, phi_i) for i < f and (0, phi_f), with
phi_i = round(K log p_i). For x in Z^f with |x_i| <= X0, x != 0, its image v has
|v|^2 >= ell^2, where ell = max(min_j |b*_j|, |b_1| / 2^((f-1)/2)) for an LLL-reduced basis.
So |sum x_i phi_i| >= T = sqrt(ell^2 - (f-1) X0^2), and K |Lambda| >= T - f X0 / 2.
Usage: python3 lattice_reduction.py
"""
import math
from fractions import Fraction
from itertools import combinations

import mpmath

mpmath.mp.dps = 600


def lll(basis, delta=Fraction(3, 4)):
    """Exact LLL on a list of integer row vectors. Returns the reduced rows and the squared
    Gram-Schmidt lengths (as Fractions)."""
    b = [list(v) for v in basis]
    n = len(b)

    def dot(u, v):
        return sum(x * y for x, y in zip(u, v))

    def gso():
        bs, mu, B = [], [[Fraction(0)] * n for _ in range(n)], []
        for i in range(n):
            v = [Fraction(x) for x in b[i]]
            for j in range(i):
                mu[i][j] = Fraction(dot(b[i], bs[j])) / B[j] if B[j] else Fraction(0)
                v = [a - mu[i][j] * c for a, c in zip(v, bs[j])]
            bs.append(v)
            B.append(dot(v, v))
        return mu, B

    mu, B = gso()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                b[k] = [a - q * c for a, c in zip(b[k], b[j])]
                mu, B = gso()
        if B[k] >= (delta - mu[k][k - 1] ** 2) * B[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            mu, B = gso()
            k = max(k - 1, 1)
    return b, B


def lambda_lower_bound(primes, X0):
    """Best rigorous lower bound for |sum c_p log p| over nonzero c with |c_p| <= X0, scanning K."""
    f = len(primes)
    logs = [mpmath.log(p) for p in primes]
    best = None
    for k in (2, 3, 4, 6, 8, 12, 16, 24, 32, 64, 128):
        K = (k * X0) ** f
        phi = [int(mpmath.nint(K * lg)) for lg in logs]
        rows = []
        for i in range(f):  # row i = basis vector b_i (rows are vectors)
            v = [0] * f
            if i < f - 1:
                v[i] = 1
            v[f - 1] = phi[i]
            rows.append(v)
        red, B = lll(rows)
        gs_min = min(B)  # squared
        b1 = sum(x * x for x in red[0])
        ell2 = max(gs_min, Fraction(b1, 2 ** (f - 1)))
        T2 = ell2 - (f - 1) * X0 * X0
        if T2 <= 0:
            continue
        T = mpmath.sqrt(mpmath.mpf(T2.numerator) / T2.denominator)
        num = T - mpmath.mpf(f * X0) / 2
        if num <= 0:
            continue
        lam = num / K
        if best is None or lam > best[0]:
            best = (lam, k)
    return best


def matveev_C(primes):
    f = len(primes)
    return mpmath.mpf('1.4') * mpmath.mpf(30) ** (f + 4) * mpmath.mpf(f + 1) ** mpmath.mpf('4.5') * \
        mpmath.fprod(mpmath.log(p) for p in primes)


def H_from_L(L, C, H_start):
    """Largest H with H < log 6 + L C (1 + log 3H): iterate down from an upper bound."""
    H = H_start
    for _ in range(200):
        Hn = mpmath.log(6) + L * C * (1 + mpmath.log(3 * H))
        if Hn >= H:
            break
        if H - Hn < 1e-6 * H:
            H = Hn
            break
        H = Hn
    return H


def reduce_set(primes, verbose=False):
    C = matveev_C(primes)
    H = (12 * C * mpmath.log(12 * mpmath.e * C)) ** 2  # CHANGING_PRIMES explicit bound
    history = []
    for it in range(12):
        X0 = int(mpmath.ceil(2 * H / mpmath.log(2))) + 1
        res = lambda_lower_bound(primes, X0)
        if res is None:
            history.append((it, H, X0, None, None))
            break
        lam, k = res
        xmax = mpmath.sqrt(1 / lam)  # x(x+2) < 1/lam  =>  x < 1/sqrt(lam)
        L = mpmath.log(xmax + 2)
        Hn = H_from_L(L, C, H)
        history.append((it, H, X0, xmax, L))
        if Hn >= H * (1 - 1e-9):
            break
        H = Hn
    return C, history


if __name__ == "__main__":
    small = [2, 3, 5, 7, 11, 13]
    print("Lattice reduction for the pure form log(r0 r2/r1^2) with changing primes in S", flush=True)
    print("S                 Matveev C      final H=log(y+2) <   final x <        log10(x bound)")
    results = []
    for f in (3, 4):
        for S in combinations(small, f):
            C, hist = reduce_set(list(S))
            # every round's x bound is valid (each H is a valid bound), so keep the smallest
            xmax = min(h[3] for h in hist if h[3] is not None)
            H = hist[-1][1]
            results.append((S, C, H, xmax))
            print(f"{str(S):17s} {mpmath.nstr(C, 4):>12s}  {mpmath.nstr(H, 5):>14s}  {mpmath.nstr(xmax, 5):>14s}"
                  f"  {mpmath.nstr(mpmath.log10(xmax), 4):>8s}   ({len(hist)} rounds)", flush=True)
    best = min(results, key=lambda r: r[3])
    print(f"\nsmallest x bound: S={best[0]}, x < {mpmath.nstr(best[3], 6)}; verified start bound is 1.4e8")
    print("all x bounds exceed 1.4e8:", all(r[3] > 1.4e8 for r in results))
