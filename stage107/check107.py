#!/usr/bin/env python3
"""Independent exact-integer checks. Nothing in Lean calls this file."""
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O")


def outside(n, w):
    while (d := gcd(n, w)) > 1:
        n //= d
    return n > 1


def pell():
    count = 0
    for w in range(1, 257):
        n, z = w, 1
        c = 2*w*w + 1
        for _ in range(32):
            n, z = c*n + 2*w*(w*w+1)*z, 2*w*n + c*z
            assert n > w and n % w == 0 and n*n+1 == (w*w+1)*z*z
            assert outside(n, w)
            count += 1
    print("Noninitial negative Pell solutions with a new prime:", count)


def powers():
    count = hits = 0
    for q in range(2, 101):
        for a in range(1, 21):
            k = q**a
            for b in range(1, 161):
                count += 1
                u, r = divmod(q**b + k, k+1)
                if r:
                    continue
                assert b % (2*a) == 0
                if isqrt(u)**2 == u:
                    assert u == k and b == 2*a
                    hits += 1
    assert hits > 0
    print("Common-base triples (q,a,b):", count, "square cases:", hits)


def hermite():
    count = 0
    for x in range(1, 321):
        X = x+1
        P = X**3-X
        for t in range(1, 385):
            y = x+t*P//2
            H = t+3*X*X-2
            g = gcd(H, P)
            r, L = H//g, P//g
            assert L*(2*(y+1)+3*X**5) == r*P*P + 5*L*X**3
            for i, (c, slope) in enumerate(((4*r-15*L, 12*r-25*L),
                                           (r, 5*L), (4*r+15*L, -12*r-25*L))):
                a, b = x+i, y+i
                assert (2*L*b-a*a*(c+a*slope)) % a**4 == 0
                odd = a//(a & -a)
                assert gcd(odd, b//gcd(b, a*a)) == gcd(odd, c)
                count += 1
    print("Hermite rows, including the odd-part gcd identity:", count)


def progression():
    # x=20, J odd and divisible by 3. Force 5^6|A, 7^6|B, 11^4|C.
    cs = [(-pow(c, -1, p**n), p**n) for c, p, n in
          [(462, 5, 6), (440, 7, 6), (420, 11, 4), (462, 73, 1), (420, 101, 1)]]
    cs += [(3, 6), (6, 13)]
    M = prod(m for _, m in cs)
    J = sum(a*pow(M//m, -1, m)*(M//m) for a, m in cs) % M
    assert 1 < J < M
    assert all((J-a) % m == M % m == 0 for a, m in cs)
    A, B, C = 1+462*J, 1+440*J, 1+420*J
    y = 20+20*21*22*J
    assert (20*A, 21*B, 22*C) == (y, y+1, y+2)
    assert A % 5**6 == B % 7**6 == C % 11**4 == 0
    assert (2*J+1) % (5*11*13) == (J-1) % (2*7**2) == 0
    # In this order every row is zero strictly to the right of its pivot
    # in the valuation matrix. The same divisibility pattern holds for J+h*M.
    vals = (A, C, 2*J+1, J-1, B, J)
    for i, p in enumerate((73, 101, 13, 2, 7, 3)):
        assert all(p % d for d in range(2, isqrt(p)+1))
        assert M % p == vals[i] % p == 0
        assert all(z % p for z in vals[i+1:])
    assert A % 73 == 0 and 20 % 73
    print(f"CRT family of nonmatches with six independent factors: J={J}+{M}*h, h>=0")


if __name__ == "__main__":
    pell()
    powers()
    hermite()
    progression()
    print("PASS")

