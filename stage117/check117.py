#!/usr/bin/env python3
"""Independent arithmetic checks. Only the Python standard library is needed."""
from math import gcd, prod

if not __debug__:
    raise SystemExit("Run without -O so that all assertions are checked.")

U, E0, M = 16777217, 33554435, 6533
m = M * 97


def rows(x, u, v):
    return u*(x+1)*(x+2)+v, u*x*(x+2)+v, u*x*(x+1)+v


def tables():
    for a, stride, center in ((5, 6, 6), (6710887, 6, 6), (E0, 3, 1)):
        xs = [pow(a, stride*i, M) for i in range(23)]
        ys = [pow(2, center*j, M) for j in range(138//center)]
        assert pow(a, stride*23, M) == pow(2, 138, M) == 1
        assert len(set(xs)) == len(xs) and len(set(ys)) == len(ys)
        hits = [(i, j) for i, x in enumerate(xs) for j, y in enumerate(ys)
                if ((x-y-U)**2-U*(y+U-1)) % M == 0]
        assert hits == [(0, 0)] and (2*U) % M
        print(f"PASS base {a}^{stride}, {len(xs)*len(ys)} comparisons, only {hits}")
    # Without the cubic restriction a trivial projected triple is available.
    assert E0 % M != 1 and rows(0, U, 1) == (E0, 1, 1)
    assert E0 % M not in xs


def val(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def rate(q, s, p):
    k = 0
    while pow(q, s, p**(k+1)) == 1:
        k += 1
    return k


def bound(u, v, A, b):
    L = v * A**(4*b)
    R = L**2 + 3*u*L + 4*u*v + L + 1
    T = 2*v*R
    return max(4*b, (R+T+u*T*(T+1)*(T+2)+2).bit_length()+2)


def depths():
    # The original Stage 116 step. This computes the bounds, not a layer search.
    P = U*(U-1)*E0
    core = {2: 24, 5: 1, 97: 1, 257: 1, 673: 1, 6710887: 1}
    assert prod(p**e for p, e in core.items()) == P
    for extra in ({}, {47: 1}, {139: 1}, {47: 1, 139: 1}):
        f = core | extra
        W = prod(extra)
        b = (1+4*U*(U+1)).bit_length()
        for p in f:
            phi = prod((r-1)*r**(e-1) for r,e in f.items() if r != p)
            for q in core:
                h = rate(q, 2*(p-1)*phi, p)
                if q != p:
                    assert h == rate(q, 2*(p-1), p) + val(phi, p)
                    assert h >= (2 if p == 2 else 1)
                else:
                    assert h == 0
                b = max(b, h)
        A = P*W
        K, k = bound(U, 1, A, b), bound(U, 1, P, b)
        assert k <= K and 4*b <= k
        print(f"PASS W={W}, b={b}, rooted exponent {4*b}, single exponent {K}, mixed exponents {k} and {4*b}")


def crt(pairs):
    x, n = 0, 1
    for p, a in pairs:
        assert gcd(n, p) == 1
        x += n*((a-x)*pow(n, -1, p) % p)
        n *= p
    return x


def lift(c, e, t, primes, h):
    # At the k-th step, the 2208*L^(k-1) increment acts on each
    # next digit with nonzero coefficient. Choose the digits by CRT.
    L = prod(primes)
    assert pow(c, e, L) == t % L
    for p in primes:
        assert pow(c, 2208, p) == 1 != pow(c, 2208, p*p)
    for k in range(1, h):
        step = 2208*L**(k-1)
        digits = []
        for p in primes:
            a = p**k
            coeff = (pow(c, step, a*p)-1)//a
            z = pow(c, e, a*p)
            assert (t-z) % a == 0
            digits.append((p, (t-z)//a*pow(coeff*z, -1, p) % p))
        e += step*crt(digits)
        assert pow(c, e, L**(k+1)) == t % L**(k+1)
    return e


def projections(u, v, bases, ss, starts):
    for p, x, init in ((47, 0, starts[0]), (139, 47, starts[1])):
        primes = (97, p, *ss)
        z = crt(((97*p, x), (v, 0), *[(a, -i) for i, a in enumerate(bases)]))
        targets = [n//gcd(n, v) for n in rows(z, u, v)]
        assert all(gcd(n, v) % prod(primes) == 1 for n in rows(z, u, v))
        for c, e, t in zip(bases, init, targets):
            f = lift(c, e, t, primes, 10)
            assert pow(c, f, prod(primes)**10) == t % prod(primes)**10
        print(f"PASS three separate-projection targets through depth 10 at {primes}")


def first_family():
    W = 8*m**2
    d = 1+17*W
    v = d+5*W*452
    r = 6710887*d+3*W*452
    u = v+2**24*d
    assert (u, v) == (916286011397627877609, 7315125856016617)
    assert gcd(u, v) == 1 and 2*u+v == 5*r
    projections(u, v, (5, 2, r), (), ((768, 2208, 2208), (192, 96, 1440)))


# Lucas certificates for the second family. Each witness has order n-1.
CERTS = {
    3: (2, [2]),
    5: (2, [2]),
    7: (3, [2, 3]),
    11: (2, [2, 5]),
    13: (2, [2, 3]),
    17: (3, [2]),
    19: (2, [2, 3]),
    23: (5, [2, 11]),
    29: (2, [2, 7]),
    37: (2, [2, 3]),
    41: (6, [2, 5]),
    43: (3, [2, 3, 7]),
    47: (5, [2, 23]),
    59: (2, [2, 29]),
    61: (2, [2, 3, 5]),
    79: (3, [2, 3, 13]),
    89: (3, [2, 11]),
    97: (5, [2, 3]),
    131: (2, [2, 5, 13]),
    137: (3, [2, 17]),
    139: (2, [2, 3, 23]),
    173: (2, [2, 43]),
    331: (3, [2, 3, 5, 11]),
    349: (2, [2, 3, 29]),
    641: (3, [2, 5]),
    709: (2, [2, 3, 59]),
    757: (2, [2, 3, 7]),
    761: (6, [2, 5, 19]),
    1049: (3, [2, 131]),
    1301: (2, [2, 5, 13]),
    2467: (2, [2, 3, 137]),
    2953: (13, [2, 3, 41]),
    3469: (2, [2, 3, 17]),
    3847: (5, [2, 3, 641]),
    4561: (11, [2, 3, 5, 19]),
    6089: (3, [2, 761]),
    15227: (2, [2, 23, 331]),
    17623: (3, [2, 3, 11, 89]),
    28619: (2, [2, 41, 349]),
    29531: (2, [2, 5, 2953]),
    229717: (2, [2, 3, 709]),
    288823: (3, [2, 3, 37, 1301]),
    846437: (2, [2, 61, 3469]),
    1724059: (2, [2, 3, 7, 4561]),
    3128533: (5, [2, 3, 11, 137, 173]),
    3675473: (3, [2, 229717]),
    51456623: (5, [2, 7, 3675473]),
    1852438429: (6, [2, 3, 51456623]),
    2095855771469: (2, [2, 79, 3847, 1724059]),
    4191711542939: (2, [2, 2095855771469]),
    25196100095377: (5, [2, 3, 7, 29531, 846437]),
    48968172505094761: (11, [2, 3, 5, 97, 757, 1852438429]),
    864353247199058045521: (31, [2, 3, 5, 7, 13, 19, 47, 97, 139]),
    2160916432822031100761: (6, [2, 5, 43, 47, 97, 139, 3128533]),
    2333765303940288938833: (15, [2, 3, 7, 19, 41, 47, 97, 139, 2467]),
    4235338092786995479723: (2, [2, 3, 97, 288823, 25196100095377]),
    9298822633770417942361: (7, [2, 3, 5, 1049, 17623, 4191711542939]),
    92988226337704179423611: (2, [2, 5, 9298822633770417942361]),
    53189265465166790630305493: (3, [2, 11, 13, 92988226337704179423611]),
    152222358834760838104871290416701: (2, [2, 5, 28619, 53189265465166790630305493]),
    161338459127560673855637127640319328369863982514457453870769: (11, [2, 3, 7, 13, 19, 47, 97, 139, 6089, 15227, 152222358834760838104871290416701]),
}


def certified():
    known = {2}
    for n, (a, factors) in sorted(CERTS.items()):
        h = n-1
        assert pow(a, h, n) == 1
        for q in factors:
            assert q in known and h % q == 0
            assert pow(a, (n-1)//q, n) != 1
            while h % q == 0:
                h //= q
        assert h == 1
        known.add(n)
    print(f"PASS {len(CERTS)} Lucas certificates")
    return known


def second_family():
    C, B, F, d, R, v = (48968172505094761, 2333765303940288938833, 864353247199058045521, 2160916432822031100761, 4235338092786995479723, 161338459127560673855637127640319328369863982514457453870769)
    D, E = 2**24*F*d, C*B*R
    u = v+D
    assert {C, B, F, d, R, v} <= certified()
    assert len({C, B, F, d, R, v}) == 6 and gcd(u, v) == 1 and 2*u+v == E
    assert D//2**24 % 8 == u % 8 == 1 and u % (3*97) == 0
    assert all(x % m**2 == 1 for x in (F, d, v))
    assert u % m**2 == U and gcd(u*v*D*E, M) == 1
    ss = (7, 13, 19)
    for l, (s, g) in enumerate(zip(ss, (2, 3, 7))):
        assert u % s == 0 and v % s == 1 and g % s != 1 and pow(g, 3, s) == 1
        for i, (q, a) in enumerate(zip((C, B, R), (2, 0, -1))):
            assert q % m**2 == pow(E0, a, m**2)
            assert q % s == pow(g, a-(i == l), s)
    print(f"PASS coverLock117 with u={u}, v={v}")
    projections(u, v, (C, D, R), ss, ((288, 92, 2208), (1248, 4, 1824)))


if __name__ == "__main__":
    tables()
    depths()
    first_family()
    second_family()
