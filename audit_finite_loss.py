"""Finite tests for FINITE_LOSS.md. Run from the repository root."""
from math import gcd, lcm, isqrt
from decimal import Decimal as D, localcontext
from paired_bounds import bound

if not __debug__:
    raise RuntimeError("Enable assertions")


def samples():
    for T in range(8, 61, 2):
        for R in range(2, 31, 2):
            h = gcd(T, R)
            i, j = T//h, R//h
            if (i*j) % 2 == 0:
                continue
            for a in range(1, (T-1)//6+1, 2):
                for b in range(1, 22, 2):
                    if gcd(a, T) == gcd(b, R) == 1:
                        yield T, R, a, b, h, i, j, T*j+a*j+3*b*i


def relation_and_height():
    count = 0
    for T, R, a, b, h, i, j, W in samples():
        orbit = set()
        u = v = 0
        while (u, v) not in orbit:
            orbit.add((u, v))
            u, v = (u+a) % T, (v+b) % R
        assert len(orbit) == lcm(T, R)
        assert T*R == h*len(orbit)
        assert max(T, b+R) <= W and h*W < 3*T*(b+R)
        H = bound(T//2, a, b+R, R//2)
        assert H < 10000*W**3  # even without the log W on this sample
        count += 1
    print("Exponent tuples, orbit indices and Runge heights:", count)


def local():
    # Build K from the vanishing quotient, then recover Q and Z by division.
    # This tests the claimed local equivalence without assuming a global match.
    count = zeros = 0
    small = list(samples())[::37]
    for p in (3, 5, 7, 13, 17, 29):
        for d in (1, 2, 3):
            mod = p**(d+1)
            for sign in (-1, 1):
                for c in (1, p-1):
                    m = sign*(1+c*p**d)
                    K = -2*pow(m+sign, -1, mod) % mod
                    Q = m*pow(K, -1, mod) % mod
                    Z = sign*pow(K, -1, mod) % mod
                    for T, R, a, b, h, i, j, W in small:
                        ok = (pow(K, h*i*j, mod) - pow(Z, a*j, mod)*pow(Q, b*i, mod)) % mod == 0
                        assert ok == (W % p == 0)
                        count += 1
                        zeros += ok
    print("Local comparisons:", count, "vanishing:", zeros)


def rectangles():
    count = zero_side = 0
    for h in range(1, 200):
        for U in (1, 2, 11, 127):
            for V in (1, 3, 29, 1000):
                r, s = isqrt(h*V//U), isqrt(h*U//V)
                assert (r+1)*(s+1) > h
                assert (2*r*U+2*s*V)**2 <= 16*h*U*V
                zero_side += min(r, s) == 0
                count += 1
    print("Weighted rectangles:", count, "one floor zero:", zero_side)


def numerical_cross_check():
    # Separate trial division and Decimal logarithms. Only loss_constant.py
    # supplies a rigorous upper enclosure.
    with localcontext() as ctx:
        ctx.prec = 25
        total = D(0)
        count = positive = 0
        for p in range(5, 2**19, 4):
            if any(p % d == 0 for d in range(3, isqrt(p)+1, 2)):
                continue
            count += 1
            L = D(p).ln()
            excess = (30*L).ln()-D(23)*L/50
            if excess > 0:
                total += excess
                positive += 1
        assert count == 21658 and 7392 < total < D("7392.507518")
        print("Trial division primes:", count, "positive:", positive)
        print("Numerical sum (cross-check only):", format(total, ".8f"))


if __name__ == "__main__":
    relation_and_height()
    local()
    rectangles()
    numerical_cross_check()
