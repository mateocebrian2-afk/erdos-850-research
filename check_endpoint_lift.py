"""Integer checks and the complete small case of ENDPOINT_LIFT.md. Python 3."""
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def primes(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def supported(ps, limit):
    if not ps:
        yield 1
        return
    p, tail = ps[0], ps[1:]
    z = 1
    while z <= limit:
        for rest in supported(tail, limit // z):
            yield z * rest
        z *= p


def small():
    centers = []
    tested = 0
    survivors = []
    for g in range(2, 216):
        for v in range(2, g + 1):
            if g % v or g * v**3 >= 12**3:
                continue
            c3 = (g // v)**3
            for a in range(1, isqrt(c3) + 1):
                N = g*a
                if N < 3 or c3 % (a*a) or gcd(a, v) != 1:
                    continue
                if g**6 >= 12**3 * (N*N - 1):
                    continue
                centers.append((N, g, v))
                # M=g*b. Every prime of b divides v. The left endpoint
                # implies M-1 <= (N-1)^(10/3) <= (N-1)^4.
                cap = (1 + (N-1)**4) // g
                for b in supported(tuple(primes(v)), cap):
                    if b <= a or gcd(a, b) != 1 or gcd(g, b) != v:
                        continue
                    M = g*b
                    tested += 1
                    if all((N+i)**10 % (M+i)**3 == 0 and
                           (M+i)**5 % (N+i)**2 == 0 for i in (-1, 1)):
                        survivors.append((N, M))
    print("Center triples (N,g,v):", sorted(centers))
    print("Center count:", len(centers), "pairs tested:", tested)
    print("Survivors:", survivors)
    assert not survivors


def identities():
    # Test the universal arithmetic on arbitrary pairs, not just matches.
    counts = [0, 0, 0]
    overlap = lifts = 0
    for N in range(3, 251):
        for M in range(N+1, N+801):
            g0 = gcd(N, M)
            a0, v = N // g0, gcd(g0, M // g0)
            ge = ae = U = d = 1
            L = []
            for i in (-1, 1):
                x, y = N+i, M+i
                g = gcd(x, y)
                b = y // g
                u, w = gcd(g, b), gcd(g*g, b)
                assert w == u*gcd(g, b//u)
                ge *= g
                ae *= x//g
                U *= u
                d *= w//u
                L.append((i, x, w))
                if x**10 % y**3 == 0:
                    assert y**3 <= (g*w)**3 * (w//u)
                if y**5 % x**2 == 0:
                    assert g**5 % (x*x*u**3) == 0
            A = a0*ae
            t, rem = divmod(2*(M-N), g0*ge)
            assert rem == 0 and t > 0
            P = 4*A + t + 3*t*N*N
            W = 2*A-t
            Z = t*P - 4*(A+t)**2
            assert Z == 3*t*t*(N*N-1) - 4*A*(A+t)
            assert (2*(A+t)) % U == W % v == 0
            assert U % d == 0 and P % (U*d) == 0
            for i, x, w in L:
                assert (W-3*i*t*N) % (v*w) == 0
                assert 2*(W-3*i*t*N) + 3*t*x*x == P
            assert (W*W - 9*t*t*N*N) % (U*d*v*v) == 0
            assert Z % (gcd(3,v)*ae*U*d) == 0
            counts[1+(Z > 0)-(Z < 0)] += 1
            overlap += gcd(ae, U) > 1
            lifts += d > 1
    assert min(counts) > 0 and overlap > 0 and lifts > 0
    print("Z signs (negative, zero, positive):", counts)
    print("Overlaps at 2:", overlap, "nontrivial lifts:", lifts)


if __name__ == "__main__":
    assert 4**3 * 6**2 < 16**3 and 4**3 * 2**2 < 9**3
    assert 32**32 * 2**78 > 12**65
    assert min(4**13*2**24, 3**31, 5**24)*1023 > 4**13 * 6**7 * 1024
    assert 8*216 == 12**3
    assert 2**54 > 12**15
    small()
    identities()
