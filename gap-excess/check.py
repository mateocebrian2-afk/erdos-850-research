"""Exact margins and regression tests for the one-excess notes. Python >= 3.9."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, lcm

if not __debug__:
    raise RuntimeError("Run without -O")


def primes(n):
    return [p for p in range(2, n + 1) if all(p % a for a in range(2, p))]


def valuation(x, p):
    assert x
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def signed_order(a, p):
    for j in range(1, (p - 1) // 2 + 1):
        if pow(a, j, p) in (1, p - 1):
            return j
    raise ArithmeticError()


def margins():
    # log 2 < 7/10, log 3 < 11/10, by the exponential series.
    for y, t in [(F(7, 10), 2), (F(11, 10), 3)]:
        assert sum(y**i / factorial(i) for i in range(8)) > t
    # Fourth power gap, and h>=6 or q=2 at x=800*log(2).
    # In each exponential versus x comparison the ratio increases thereafter.
    assert 30 * 1024 < 2**136
    assert (5 * 560)**3 < 2**80
    assert 2 * 560 < 2**144
    # h=5. Upper ratio <= 1+2/M^(1/5), lower >= 2^(7/176).
    margin = 800 * F(13, 2200) - F(75, 16)
    assert margin == F(7, 176)
    assert (1 + F(2, 2**160))**176 < 2**7
    assert F(1, 5) + F(13, 2200) > F(".2059")
    print("Fourth power gap, order losses and lifting margins OK")


def weights():
    # Both sides of the balance identity have degree <= 2 in each variable.
    grid = (F(0), F(1, 200), F(1, 100))
    for z, c, eta, delta in product(grid, repeat=4):
        T = (1 - z - c) / 2
        a, b = (T + delta) / 2, (T - delta) / 2
        left = 4 * (a * (2*a+z) + 2*b*b + c * (1-eta-T))
        right = 1-z-z*z/4 + 3*c*(z+c) - 4*eta*c + 4*(delta+z/4)**2
        assert left == right
    bound = 1 - F(1, 100) - F(1, 40000)
    assert bound == F(989975, 1000000)
    assert 4 * (F(".05257") - F(1, 400))**2 > 1-bound
    small = [a for a in primes(101) if F(a-1, a) < bound]
    assert small == primes(97)
    # Minimum of (1-2eta)*d*u^2/(4xy)-u.
    for d, eta, x, y in product([F(1), F(96, 97), F(2)], grid,
                                  [F(1,4), F(1,200)], [F(1,2), F(1,100)]):
        a = (1-2*eta)*d/(4*x*y)
        u = 2*x*y/(d*(1-2*eta))
        assert 2*a*u == 1 and a*u*u-u == -x*y/(d*(1-2*eta))
    for a in range(1, 102):
        phi = lambda b: sum(gcd(i,b) == 1 for i in range(1,b+1))
        for d in range(1, a+1):
            if a % d == 0:
                assert phi(d) <= phi(a)
                if a % 2:
                    assert phi(2*d) == phi(d)
    print("Balance polynomial OK, totient threshold", bound)
    print("Excluded odd prime exponents", small[1:])


def dimension():
    columns = list(product(range(122), range(17), range(2)))
    n = len(columns)
    k = 2 * sum(a+2*b < 24 for a in range(24) for b in range(12))
    assert (n, k, n-k) == (4148, 312, 3836)
    real = sum(F(".005")*i + F(".5")*j + h for i,j,h in columns)
    loss = k*(F(".505")*121 + F(".005")*16 + 1)
    scale = (n-k)*(F(".005")*121 - F(".48")*24)
    assert real+loss+scale == F("-2547.45")
    assert F(".505")*121 + 8 + 1 < 71 < -(real+loss+scale)
    print("Index two: columns", n, "conditions <=", k, "log coefficient <=", real+loss+scale)


def volumes():
    rho, large = F(".2059"), F(".2449")
    assert large < F(".49") / 2
    for b in (2, 3):
        vol = sum(F(comb(b,j), factorial(j)*factorial(b-j)) for j in range(b+1))
        c = vol / 2**b
        assert c == {2:F(3,4), 3:F(5,12)}[b]
        bounds = [1/(2*c*t**b) for t in (rho, large)]
        cut = [int(x) for x in bounds]
        assert all(x < j+1 for x,j in zip(bounds, cut))
        assert cut == {2:[15,11], 3:[137,81]}[b]
        if b == 2:
            assert 2*c*rho**2 > 11*F("1.1")*F(".005")
            assert 1/(c*rho**2) < 32
        print("Dimension", b, "index caps", *cut)


def local_examples():
    # Synthetic local tests only. No global matches are presumed.
    tests = 0
    for q in primes(101)[1:]:
        for P in primes(19):
            if P == q:
                continue
            j = signed_order(P, q)
            assert (q-1) % (2*j) == 0
            sig = 1 if pow(P, j, q) == 1 else -1
            r = valuation(P**j - sig, q)
            assert valuation(P**(q-1)-1, q) == r
            for h in (1,2,3,4,5,q):
                assert valuation(P**(j*h)-sig**h, q) == r+valuation(h,q)
                tests += 1
    print("Signed lifting examples", tests)
    count = [0,0]
    for q in primes(61)[2:]:
        for p,Q in [(2,3),(3,2),(2,5),(3,7)]:
            if q == Q:
                continue
            I = lcm(signed_order(p,q),signed_order(Q,q))
            table = {}
            for A,B in product(range(13),range(1,13)):
                n = p**A * Q**B
                if n % q in (1,q-1):
                    sign = 1 if n % q == 1 else -1
                    table[A,B] = (sign, valuation(n-sign,q))
            for (A,B),(C,E) in product(table, repeat=2):
                k,r = table[A,B]
                l,w = table[C,E]
                if (A-C)*(B-E) >= 0 or (A+C)%2 or (B+E)%2 or k != l or w <= r:
                    continue
                J = abs(A*E-B*C)//2
                assert J % I == 0
                root = p**((A+C)//2)*Q**((B+E)//2)
                assert (root**2 - 1) % q**r == 0
                if J % q and E % q and (C == 0 or C % q):
                    assert valuation(p**(q-1)-1,q) == r
                    assert valuation(Q**(q-1)-1,q) == (r if C else w)
                    count[int(C == 0)] += 1
    assert min(count) > 0
    print("Averaged-row and elimination samples (C>0, C=0)", *count)


if __name__ == "__main__":
    margins()
    weights()
    dimension()
    volumes()
    local_examples()
