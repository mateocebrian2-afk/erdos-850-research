"""Finite algebra tests for the three arguments. Python 3.9+, standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt

H = (-1, 0, 1)


def check(test):
    if not test:
        raise ArithmeticError("consistency check failed")


def rank(rows):
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                pivots[i] = row
                break
            b = pivots[i]
            row = [b[i]*a-row[i]*c for a, c in zip(row, b)]
            g = gcd(*row)
            if g:
                row = [c//g for c in row]
    return len(pivots)


def translated_blocks():
    count = 0
    for r in range(1, 11):
        for L in range(2*r, 2*r+7):
            for x in range(L+1):
                y0 = max(0, (2*r-x+1)//2)
                for shift in (-2, 2):
                    # Rows of (m+shift)^y in m, after fixing the power of X_h.
                    mat = [[comb(y,j)*shift**(y-j) if j <= y else 0
                            for j in range(L-x+1)] for y in range(y0, L-x+1)]
                    dim = rank(mat)
                    check(dim == len(mat) <= L-r+1)
                    count += 1
            slacks = Counter(x+2*y-2*r for x in range(L+1)
                             for y in range(L-x+1) if x+2*y >= 2*r)
            check(max(slacks.values()) <= L-r+1)
    print("Ranks of translated coefficient blocks:", count)


def v2(v):
    return (v & -v).bit_length()-1


def endpoints():
    cases = crossed = 0
    for N in range(3, 160):
        for M in range(N+2, 230, 2):
            for i,j in combinations(H, 2):
                k = -i-j
                x = {h: v2(N+h) for h in H}
                y = {h: v2(M+h) for h in H}
                q = {h: min(2*x[h], y[h]) for h in H}
                h,l = (i,j) if x[i] >= x[j] else (j,i)
                target = x[k]+y[k]+2*(x[h]+x[l])
                if x[h] > 1 and y[k] > 1:
                    check(abs(h-k) == 2 and q[h] == 1 and q[l] == 0)
                    check(target == 2*x[h]+y[k]+1)
                    crossed += 1
                elif x[h] > 1:
                    check(q[l] <= 2 and target <= 2*x[h]+4)
                elif max(x[k], y[k]) > 1:
                    check(max(q[i], q[j]) <= 2 and target <= x[k]+y[k]+4)
                else:
                    check(target <= 6)
                cases += 1
    print("Ordered local configurations at 2:", cases, "crossed:", crossed)


def pell_forms():
    count = matrices = 0
    # General inputs to test identities. They are not asserted to be matches.
    for M in range(4, 201):
        for i,j in combinations(H, 2):
            W = (M+i)*(M+j)
            T = max(b for b in range(1, isqrt(W)+1) if W % (b*b) == 0)
            D = W//(T*T)
            d = j-i
            z = F(D*T, M+i)
            p, q = z.numerator, z.denominator
            ell = p*p-D*q*q
            check(1 <= ell <= D*d and (M+i) % (q*q) == 0)
            for N in (3, (M+3)//2, M-1):
                c = F(M-N, D*T)
                u,v = c.numerator,c.denominator
                Z = 1
                for h in (i,j):
                    Z *= (M+h)//gcd((N+h)**2, M+h)
                check((d*D*Z) % (v*v) == 0)
                for h in H:
                    P = D*d*q*q+(h-i)*ell
                    check(P == ell*(M+h))
                    check(v*P-u*D*d*p*q == ell*v*(N+h))
                count += 1
    for f in range(3, 10):
        for (i,j), D, h, l in product(combinations(H, 2), (2,3,7,30), H, H):
            mat = []
            for a in range(f-1):
                for b, shift in enumerate((h,l)):
                    row = [0]*(2*f+2)
                    if b == 0:
                        row[a+1] = -D*(j-i)
                    row[f+1+a] = D*(j-shift)
                    row[f+1+a+2] = shift-i
                    mat.append(row)
            check(rank(mat) == 2*(f-1))
            matrices += 1
    print("Pell parametrization identities:", count)
    print("Independent finite-place forms:", matrices)


def ratios_and_constants():
    cases = 0
    for m in range(1, 101):
        delta = F(m,100)
        t = 2+delta/2
        C = (t*t-4)/(8*(t-1))
        phi = 1+(t-2)*(5*t-2)/(t*(t+2))
        check(-C*phi == 2-t+(t*t-4)/(4*t))
        check(C >= 3*delta/16 and phi <= 1+delta/2)
        check(C*delta/(2+10*C) >= 3*delta**2/(32+30*delta))
    for ds in product(range(-6,7), repeat=3):
        for e in range(1, 2*max(map(abs,ds))+1):
            ms = [((2*abs(d)+e)//(2*e))*(1 if d>0 else -1) for d in ds]
            check(any(ms))
            for d,m in zip(ds, ms):
                check(abs(d-e*m) == min(d % e, (-d) % e))
            cases += 1
    check(2*F(2434,100)*16*4 <= 3116)
    check(3116*21**2 < 2_000_000)
    # e^20 > 2,000,001 by a truncated exponential series.
    term = total = F(1)
    for j in range(1, 21):
        term *= F(20,j)
        total += term
    check(total > 2_000_001)
    print("Nearest-multiple tests:", cases)
    print("Rational specializations and numerical constants: OK")


if __name__ == "__main__":
    translated_blocks()
    endpoints()
    pell_forms()
    ratios_and_constants()
    print("All finite checks passed.")
