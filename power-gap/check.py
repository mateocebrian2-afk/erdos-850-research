"""Finite consistency checks for the two power bounds. Python 3.9+."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import comb, gcd

SHIFTS = (-1, 0, 1)


def check(condition):
    if not condition:
        raise ArithmeticError("consistency check failed")


def triangle(L, w):
    return [(x, d - x) for d in range(L, L + w + 1) for x in range(d + 1)]


def rank(rows):
    # Fraction-free elimination over Q with gcd reduction.
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                pivots[i] = row
                break
            base = pivots[i]
            row = [base[i] * a - row[i] * b for a, b in zip(row, base)]
            g = gcd(*row)
            if g:
                row = [a // g for a in row]
    return len(pivots)


def translation_rows(cols, k, r):
    for h in SHIFTS:
        if h == k:
            continue
        for y in range(r):
            for x in range(2 * (r - y)):
                yield [comb(a, x) * comb(b, y) * (k - h) ** (a + b - x - y)
                       if a >= x and b >= y else 0 for a, b in cols]


def counts():
    counted = matrices = 0
    for r in range(1, 22):
        for L in (0, 1, 2, 5, 2*r, 5*r):
            cols = triangle(L, 2*r)
            C = 2*r*(r+1)
            K = comb(2*r+2, 3)
            B = sum(sorted((x for x, y in cols), reverse=True)[:C])
            check(B == L*C+K)
            check(len(cols)-C == (2*r+1)*L+r+1)
            check(sum(x+y-L for x, y in cols) == L*(C-r)+2*K)
            check(2*(sum(x for x, y in cols)-B) == (2*r+1)*L**2+L)
            counted += 1
        if r <= 6:
            for L in (0, 1, r+2, 3*r):
                for k in SHIFTS:
                    cols = triangle(L, 2*r)
                    check(rank(translation_rows(cols, k, r)) == 2*r*(r+1))
                    matrices += 1
    print("Degree and omitted-column sums:", counted)
    print("Full-rank translation matrices over Q:", matrices)


def local_counts():
    cases = labels = 0
    for r in range(1, 10):
        for T in range(2*r, 5*r+1):
            cols = triangle(0, T)
            dim = len(cols) - 2*r*(r+1)
            allowed = [(x,y) for x,y in cols if x+2*y >= 2*r]
            for values, b in [
                ([T-x-y for x, y in cols], T+1),
                ([x for x, y in allowed], T-r+1),
                ([x+2*y-2*r for x,y in allowed], T-r+1),
            ]:
                check(min(values) >= 0 and max(Counter(values).values()) <= b)
                check(2*b*sum(sorted(values)[:dim]) >= dim*(dim-b))
                labels += 1
            for mu in (1, 2, 3, 5, 11, 23):
                for sigma in (1, 2, 3, 4, 6, 9, 10, 22, 46, 61):
                    e = min(2*mu, sigma)
                    vals = sorted(x*mu + y*sigma - r*e for x, y in allowed)
                    b = T-r+1
                    check(vals[0] >= 0)
                    check(2*b*sum(vals[:dim]) >= mu*dim*(dim-b))
                    cases += 1
    print("Column capacity checks:", labels)
    print("Local valuation sums, including both sides of doubling:", cases)


def v2(n):
    return (n & -n).bit_length() - 1


def overlap():
    total = crossed = 0
    # Test the 2-adic steps in isolation. Odd-prime supports need not match here.
    for N in range(3, 180):
        for M in range(N+2, 270, 2):
            x = {h: v2(N+h) for h in SHIFTS}
            y = {h: v2(M+h) for h in SHIFTS}
            q = {h: min(2*x[h], y[h]) for h in SHIFTS}
            for i,j,k in permutations(SHIFTS):
                vals = (min(x[k], y[k]), q[i], q[j])
                check(sorted(vals)[1] <= 1)
                if x[k] != y[k] or x[k]+y[k] > 2:
                    check(max(q[i], q[j]) <= 2)
                if x[i] > 1:
                    check(q[j] <= 2)
                crossed += int(x[i] > 1 and y[j] > 1)
                total += 1
    print("Ordered 2-adic overlap tests:", total, "including crossed cases:", crossed)


def constants():
    check(F(8,3)*F(3,32) == F(1,2)**2)
    t = F(5,2)
    check(2-t+(t*t-4)/(4*t)*(1+t*2/(2*(t-1))) == F(1,10))
    for m in range(1, 101):
        d = F(m, 100)
        t = 2+d/2
        B = (t*t-4)/(8*(t-1))
        phi = 2*(t-1)*(3*t-2)/(t*(t+2))
        check(B >= 3*d/16 and phi <= 1+d/2)
        check(-B*phi == 2-t+(t*t-4)/(4*t))
        check(d*B/(2+4*B) >= 3*d*d/(32+12*d))
    d = F(1, 2)
    check(3*d*d/(32+12*d) == F(3,152))
    print("Rational specializations: OK")


if __name__ == "__main__":
    counts()
    local_counts()
    overlap()
    constants()
    print("All finite checks passed.")
