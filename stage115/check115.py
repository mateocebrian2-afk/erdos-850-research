#!/usr/bin/env python3
"""Independent arithmetic checks for the examples and exact-order identities."""

from math import gcd, lcm


def prime_powers(n):
    p = 2
    while p*p <= n:
        q = 1
        while n % p == 0:
            n //= p
            q *= p
        if q > 1:
            yield p, q
        p += 1
    if n > 1:
        yield n, n


def prime(n):
    return n >= 2 and list(prime_powers(n)) == [(n, n)]


def generated(m, bases):
    seen = {1 % m}
    todo = list(seen)
    while todo:
        n = todo.pop()
        for b in bases:
            k = n*b % m
            if k not in seen:
                todo.append(k)
                seen.add(k)
    return seen


def auxiliary():
    for u, s, p, q, center in ((16777217, 257, 5, 6710887, (2,)),
                                (34668545, 5, 53, 1308247, (2, 23))):
        assert u % s == 0 and p*q == 2*u+1 and prime(p) and prime(q)
        assert tuple(t for t, _ in prime_powers(u-1)) == center
        assert gcd(3, u*(u-1)*(2*u+1)) == 1
        for support in ((p,), (q,), center):
            assert {z % 3 for z in generated(3*s, support) if z % s == 1} == {1}
        for x in range(3):
            assert [v % 3 for v in (u*(x+1)*(x+2)+1, u*x*(x+2)+1, u*x*(x+1)+1)].count(1) == 2
        print(f"PASS all allowed supports tested modulo {3*s} for u={u}")


def periods():
    groups = joins = 0
    for m in range(2, 601):
        rad = 1
        for p, _ in prime_powers(m):
            rad *= p
        for a in range(1, m, rad):
            orbit = generated(m, [a])
            g = gcd(m, a-1)
            if m % 2 or (a-1) % 4 == 0:
                assert orbit == set(range(1, m, g))
                groups += 1
            r = m//g
            b = m//gcd(m, (a-1)*(2*a+1))
            assert lcm(b, len(orbit)) == r
            joins += 1
    print(f"PASS {groups} principal subgroups and {joins} lcm identities")



def square_transfer():
    count = 0
    for u in range(1, 45):
        for x in range(1, 101):
            X = x+1
            v = u+3*x
            a = u*X*(X+1)+v
            b = u*(X*X-1)+v
            c = u*X*(X-1)+v
            for m in range(2, 101):
                if (a-v) % m or (c-v) % m:
                    continue
                t = m//gcd(m, 2*u)
                if t == 1:
                    continue
                assert X % t == 0
                assert (b+u-v) % (t*t) == (a+c-2*v) % (t*t) == (a*c-v*v) % (t*t) == 0
                count += 1
    print(f"PASS {count} nontrivial endpoint transfers to the squared modulus")


def simultaneous_model115():
    """Independent witnesses at small depths in both fixed models."""
    from math import prod, comb

    def crt(rows):
        modulus = prod(m for _, m in rows)
        return sum(z * (modulus//m) * pow(modulus//m, -1, m)
                   for z, m in rows) % modulus

    def endpoint(u, p, shift, n):
        x = -2 if not shift else 0
        for h in range(2, n+1):
            m = p**h
            f = u*(x+shift)*(x+shift+1)+1
            x = (x - f*pow(u*(2*x+2*shift+1), -1, m)) % m
        return x

    for u, bases, periods, binary, depths in (
            (16777217, (5, 2, 6710887), (858993408, 53687088, 5376), (10, 11),
             {2: 24, 5: 1, 97: 1, 257: 1, 673: 1, 6710887: 1}),
            (34668545, (53, 34668544, 1308247), (4662588744, 11338132, 277992),
             (5, 6), {2: 16, 5: 1, 23: 2, 53: 1, 2377: 1, 2917: 1, 1308247: 1})):
        ell, _, r = bases
        pool = u*(u-1)*(2*u+1)
        assert pool == prod(p**q for p, q in depths.items())
        root = 4096 if u == 16777217 else 5888
        assert root**2 == u-1 and ell*r == 2*u+1
        for n in range(1, 13):
            # root / sqrt(1+D) via a binomial series at every divisor of D.
            z = sum((-1)**j * comb(2*j, j) * ((u-1)//4)**j for j in range(2*n))
            x = crt([(root*z-1, (u-1)**n), (endpoint(u, ell, 1, n), ell**n),
                     (endpoint(u, r, 0, n), r**n)])
            y = x+u*x*(x+1)*(x+2)
            assert x % ell == (x+1) % root == (x+2) % r == 0
            assert x < pool**n
            for i, (b, K) in enumerate(zip(bases, periods)):
                t, rem = divmod(y+i, x+i)
                assert rem == 0
                corrections = []
                for p, q in depths.items():
                    h = q*n
                    if b % p == 0:
                        assert t % (p**h) == 0
                        continue
                    start = binary[i//2] if p == 2 else 1
                    assert t % (p**start) == 1
                    assert pow(b, K, p**start) == 1
                    assert pow(b, K, p**(start+1)) != 1
                    # Lift the common exponent one digit at a time for this example.
                    j, step = 0, 1
                    for d in range(start, h):
                        m = p**(d+1)
                        slope = (pow(b, K*step, m)-1) // (m//p)
                        delta = (t-pow(b, K*j, m)) // (m//p)
                        j += step*((delta*pow(slope, -1, p)) % p)
                        step *= p
                    corrections.append((j, step))
                e = K*(crt(corrections) + prod(m for _, m in corrections))
                assert e >= 24*n and pow(b, e, pool**n) == t % (pool**n)
                if i == 1 and u == 34668545:
                    # Independent extra power of 2 at unchanged precision.
                    rest = u*(2*u+1)
                    phi = prod((q//p)*(p-1) for p, q in prime_powers(rest))
                    delta = phi*rest**(n-1)
                    assert pow(b, e, pool**n)*pow(2, delta, pool**n) % (pool**n) == t % (pool**n)
                    assert (16*e+delta)*2 != 2*e*16
                for p in depths:
                    assert ((x+i) % p == 0) == ((y+i) % p == 0)
        print(f"PASS all three rows modulo (uvDE)^n for u={u}, v=1, depths 1 through 12")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without optimization")
    auxiliary()
    periods()
    square_transfer()
    simultaneous_model115()
