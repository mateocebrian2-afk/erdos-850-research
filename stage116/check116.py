#!/usr/bin/env python3
"""Independent checks for Stage 116. No input from these computations enters Lean."""
from math import gcd, prod, comb


def primes(n):
    q = 2
    while q*q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        yield n


def prime(n):
    return n >= 2 and next(primes(n)) == n


def phi(n):
    for p in list(primes(n)):
        n = n//p*(p-1)
    return n


def rows(u, v, x):
    return (u*(x+1)*(x+2)+v, u*x*(x+2)+v, u*x*(x+1)+v)


def resultants():
    count = 0
    for u in range(1, 41):
        for v in range(1, 41):
            if gcd(u, v) != 1 or u == v:
                continue
            for x in range(31):
                Z = rows(u, v, x)
                for i, c in enumerate(Z):
                    for j, b in enumerate(Z):
                        if i == j:
                            continue
                        r = c*c + (u*c if i == 1 else -2*u*c)
                        r += u*v*(1 if 1 in (i, j) else 4)
                        assert r != 0 and r % b == 0
                        assert abs(r) <= c*c + 3*u*c + 4*u*v + c + 1
                        count += 1
    print(f"PASS {count} ordered nonzero resultant checks")


def agreement(s, q):
    return (q % 3, pow(q, s//2, s)) in ((1, 1), (2, s-1))


def family():
    count = 0
    for a in range(100):
        for b in range(100):
            r = 25253 + 135720*(a+2*b)
            d = 12541 + 135720*b
            v = 1039021 + 8459880*a + 11129040*b
            if not all(map(prime, (r, d, v))):
                continue
            u = v + 64*d
            assert gcd(u, v) == 1 and u == 1841645 + 8459880*a + 19815120*b
            D, E = u-v, 2*u+v
            assert E == 11*17*r and (u*v*D*E) % 3 and u % 8 == d % 8
            for s, omit in zip((5, 13, 29), (11, 17, r)):
                assert u % s == 0 and all(agreement(s, p) for p in (2, d, v))
                assert [l for l in (11, 17, r) if not agreement(s, l)] == [omit]
            count += 1
    assert count > 0
    print(f"PASS {count} prime triples in the parameter box 0 <= a,b < 100")


U, R = 16777217, 6710887
P = U*(U-1)*(2*U+1)
BASE = (5, 2, R)
AUX = 47*139


def clash():
    assert gcd(P, AUX) == 1 and gcd(P*phi(P), 23*47*139) == 1
    for b in BASE:
        assert all(e % 6 == 0 for e in range(96) if pow(b, e, 97) == 1)
        assert pow(b, 138, AUX) == 1
        for p in (47, 139):
            assert pow(b, p-1, p*p) != 1
    for m in (47, 139, AUX):
        powers = [{pow(b, 6*j, m) for j in range(23)} for b in BASE]
        assert all(len(s) == 23 for s in powers)
        allowed = [x for x in range(m) if all(t % m in s for t, s in zip(rows(U, 1, x), powers))]
        expected = {47: [0, 9, 10, 15, 30, 35, 36, 45], 139: [47, 53, 84, 90], AUX: []}
        assert allowed == expected[m]
        print(f"PASS direct local enumeration modulo {m}, x = {allowed}")
    for b in (5, R):
        pairs = [(i, j) for i in range(23) for j in range(23)
                 for a in [pow(b, 6*i, AUX)] for c in [pow(2, 6*j, AUX)]
                 if ((a-c-U)**2-U*(c+U-1)) % AUX == 0]
        assert pairs == [(0, 0)]
    print("PASS 1058 quadratic comparisons, only (0,0) for either endpoint base")


def crt(pairs):
    m = prod(r for _, r in pairs)
    return sum(x*(m//r)*pow(m//r, -1, r) for x, r in pairs) % m


def lower(n):
    # Independent Newton lifts of the endpoints and a binary binomial series
    # as in the computational check for Stage 115.
    z = sum((-1)**j * comb(2*j, j) * ((U-1)//4)**j for j in range(2*n))
    congr = [(4096*z-1, (U-1)**n)]
    for p, shift in ((5, 1), (R, 0)):
        x = 0 if shift else -2
        for h in range(2, n+1):
            m = p**h
            f = U*(x+shift)*(x+shift+1)+1
            x = (x - f*pow(U*(2*x+2*shift+1), -1, m)) % m
        congr.append((x, p**n))
    return crt(congr)


def individual():
    depths = {2: 24, 5: 1, 97: 1, 257: 1, 673: 1, R: 1}
    assert P == prod(p**k for p, k in depths.items())
    count = 0
    for n in range(1, 11):
        x = lower(n)
        for p, a, powers in ((47, 0, (78, 0, 0)), (139, 47, (54, 96, 60))):
            w = crt([(x, P**n), (a, p**n)])
            y = w+U*w*(w+1)*(w+2)
            assert all((w+i) % b == 0 for i, b in enumerate(BASE))
            for i, (b, K) in enumerate(zip(BASE, (858993408, 53687088, 5376))):
                t = rows(U, 1, w)[i]
                assert (w+i)*t == y+i
                assert K % 6 == 0 and K % 23
                j0 = (powers[i]//6*pow(K//6, -1, 23)) % 23
                # Solve the first auxiliary digit and the internal congruences
                # in one CRT, then check the *same* exponent on the full modulus.
                assert pow(b, K*j0, p) == t % p
                data = []
                for l, depth in {**depths, p: 1}.items():
                    if l == b:
                        assert t % (l**(depth*n)) == 0
                        continue
                    j, step = (j0, 23) if l == p else (0, 1)
                    start = (10 if i == 0 else 11) if l == 2 else 1
                    assert pow(b, K*j, l**start) == t % (l**start)
                    for d in range(start, depth*n):
                        m = l**(d+1)
                        slope = (pow(b, K*step, m)-1) // (m//l)
                        cur = pow(b, K*j, m)
                        delta = (t-cur) // (m//l)
                        j += step*((delta*pow(slope*cur, -1, l)) % l)
                        step *= l
                    data.append((j, step))
                e = K*(crt(data) + prod(r for _, r in data))
                assert e >= 24*n and pow(b, e, (P*p)**n) == t % ((P*p)**n)
                for l in (*depths, p):
                    assert ((w+i) % l == 0) == ((y+i) % l == 0)
                count += 1
    print(f"PASS {count} individual row lifts at (P*p)^n, p=47,139 and 1 <= n <= 10")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without optimization")
    resultants()
    family()
    clash()
    individual()
