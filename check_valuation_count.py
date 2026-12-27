"""Exact consistency checks for VALUATION_COUNT.md. Python 3, standard library."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, gcd, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

TABLE = """
2 1   1/16  1/16 5/8     7/16
2 3/2 1/5   2/15 4/15    3/5
2 2   7/16  1/8  0       11/16
3 1   1/64  1/64 27/32   5/16
3 3/2 1/30  1/42 163/210 16/35
3 5/3 1/22  2/77 115/154 349/693
3 2   2/27  1/27 2/3     16/27
3 5/2 1/7   2/35 18/35   5/7
3 3   1/3   1/15 4/15    4/5
3 4   2/3   1/21 0       6/7
"""


def weights():
    for line in TABLE.strip().splitlines():
        k, A, a, b, g, bound = map(F, line.split())
        assert a > 0 and b > 0 and g >= 0
        # Anything beyond these two limits contributes zero.
        terms = [1-a*r-b*s-g*min(r, s)
                 for r in range(1, int(1/a)+1)
                 for s in range(1, int(1/b)+1) if gcd(r, s) == 1]
        positive = [c for c in terms if c > 0]
        assert sum(positive) <= 1
        assert a+A*b+A*g/k == bound
        print(f"k={k} A={A} positive={len(positive)} sum={sum(positive)} exponent={bound}")

    for k in range(2, 101):
        J = 4*(k-1)
        lo = F(1, 2*J*k)
        masses = {(1, 1): lo}
        for t in range(2, J+2):
            masses[1, t] = masses[t, 1] = lo if t <= J else lo/2
        R = sum(masses.values())
        assert R == F(1, k)
        assert sum(r*c for (r, s), c in masses.items()) == 1
        assert sum(s*c for (r, s), c in masses.items()) == 1
        assert R-max(masses.values()) == F(1, k)-F(1, 8*k*(k-1))
    print("Formal distributions verified for lengths 2 through 100")


def crt_estimates():
    for k in range(2, 101):
        h = (3*k+1)//2
        theta = F(h+3, (h+1)*(k+2))
        B = 1-k*theta
        assert F(1, h) < theta < F(1, k)
        assert F(1, h+1)+B/2 == theta
        diff = k-2+theta-comb(h-1, 2)*B
        j = k-2-k%2
        c = 3 if k%2 else F(13, 4)
        assert diff*(h+1)*(k+2) == F(3, 8)*j**3+c*j*j+F(15, 2)*j+2
        assert diff > 0
        if k <= 3:
            print(f"CRT general exponent k={k}: {theta}")
    E = F(5, 19)
    B = 1-3*E
    assert F(1, 5) < E and B < E and 2+E == 1+6*B
    assert (1+B+(1-E)/2)/6 == E
    print(f"Refined CRT exponent k=3: {E}")
    for r in range(1, 101):
        for s in range(1, 101):
            assert 2*(r > s)+(r != 2*s) <= r
    print("Local divisibility tests for the normalized difference: 10000")


def divisibilities(limit=200000):
    rad = [1]*(limit+2)
    for p in range(2, limit+2):
        if rad[p] == 1:
            for j in range(p, limit+2, p):
                rad[j] *= p
    fibres = defaultdict(list)
    for n in range(1, limit+1):
        fibres[rad[n], rad[n+1]].append(n)
    pairs = [(n, m) for xs in fibres.values() for n in xs for m in xs if n < m]
    assert (2, 8) in pairs and (75, 1215) in pairs
    zeros = []
    count = 0
    for n, m in pairs:
        g, h = gcd(n, m), gcd(n+1, m+1)
        assert (m-n) % (g*h) == 0
        t, a, b = (m-n)//(g*h), n//g, (n+1)//h
        assert (a*b+t) % rad[m//g] == 0
        S = 1
        for i in (0, 1):
            x, y = n+i, m+i
            e = 1-2*i
            for r in range(1, 9):
                for s in range(1, 9):
                    if gcd(r, s) != 1:
                        continue
                    ratio = F(x**s, y**r)
                    U, V = ratio.numerator, ratio.denominator
                    assert (V*(-e)**s-U*(-e)**r) % rad[x+e] == 0
                    count += 1
            S *= prod(p for p in factors(rad[x]) if val(x, p) != 2*val(y, p))
        assert n*(n+1) % ((rad[a]*rad[b])**2*S) == 0
        for v, w in [(n, m), (m, n)]:
            for q in factors(rad[v]):
                s = val(w, q)
                C, B = v//q, w//q**s
                K = C**s+(-1)**s*B
                assert K % rad[v+1] == 0
                if K == 0:
                    zeros.append((v, w, q))
    assert zeros == [(2, 8, 2)]
    print(f"Two-position matches with n<m<={limit}: {pairs}")
    print(f"Neighbor divisibilities checked: {count}, zero cases (n,m,q): {zeros}")


def factors(r):
    p = 2
    while p*p <= r:
        if r % p == 0:
            yield p
            r //= p
        p += 1
    if r > 1:
        yield r


def val(n, p):
    s = 0
    while n % p == 0:
        s += 1
        n //= p
    return s


if __name__ == "__main__":
    weights()
    crt_estimates()
    divisibilities()
    print("All checks passed.")
