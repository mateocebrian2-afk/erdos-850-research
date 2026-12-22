"""Reproduce the three square cases. Requires the compiled pell_scan."""
from collections import Counter
from itertools import product
from math import gcd, isqrt, prod
from subprocess import check_output

from sharp_checks import lifted, refine

LIMIT = 10**6


def factors(n):
    assert n > 0
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            yield p, e
        p += 1 if p == 2 else 2
    if n > 1:
        yield n, 1


def core(n):
    return prod(p**(1 if e % 2 else 2) for p, e in factors(n))


def square(n):
    return isqrt(n)**2 == n


def unit_tests():
    # Odd Chebyshev factor and its derivative at 1.
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        if p >= 5:
            assert 2*sum(j*j for j in range(1, (p+1)//2)) % p == 0
        for z in range(-20, 21):
            t = [1, z]
            for j in range(2, p+1):
                t.append(2*z*t[-1]-t[-2])
            f = 1+2*sum(t[1:(p+1)//2])
            assert t[p]-1 == (z-1)*f*f
            if abs(z) >= 2:
                assert abs(f) > (p if p >= 5 else 1)
    for r in range(1, 1001):
        for h, coefficient, v in ((-1, 5, 7+125*r), (2, 7, 10+343*r)):
            n, rem = divmod(v*v-h, coefficient**2)
            assert rem == 0 and gcd(n, coefficient) == 1
            if h == 2:
                assert (n % 2 == 0) == (r % 2 == 0)
        xa = ((7+125*(1+3*r))**2+1)//25-2
        xb = ((10+343*(3+33*r))**2-2)//49
        xc = ((10+686*(10+15*r))**2-2)//98-1
        assert xa % 5 == (xa+1) % 3 == 0
        assert (xb+2) % 11 == (xb+1) % 3 == 0
        assert (xc+2) % 3 == xc % 5 == 0
    print("Odd-index identities and progression checks passed")


def read_scan():
    rows = []
    for line in check_output(["./pell_scan", str(LIMIT)], text=True).splitlines():
        case, d, b, y = line.split()
        d, b, y = int(d), int(b), int(y)
        assert y > 0 and b > 0 and 1 <= d <= LIMIT
        n = y+{"A": 2, "B": 0, "C": 1}[case]
        assert d*b*b == n and core(n) == d
        if case == "C":
            assert y % 2 == 0 and square((y+2)//2)
        else:
            assert square(y+(1 if case == "A" else 2))
        rows.append((case, d, b, y))
    assert len({(c, d) for c, d, b, y in rows}) == len(rows)
    return rows


def direct_check(rows, stop=10**6):
    # Independently generate all applicable starts in a bounded interval.
    actual = {(c, y) for c, d, b, y in rows if y <= stop}
    expected = set()
    for v in range(2, isqrt(stop+2)+1):
        for c, y, k in (("A", v*v-1, 2), ("B", v*v-2, 0), ("C", 2*v*v-2, 1)):
            if y <= stop and core(y+k) <= LIMIT:
                expected.add((c, y))
    assert actual == expected
    print("Direct agreement through", stop, "tagged starts", len(expected))


def branches(y, S, q):
    # Equal prime supports. If q divides some term, omit this extra test.
    if any((y+i) % q == 0 for i in range(3)):
        yield [None]*3
        return
    order = (q-1) & -(q-1)
    odd = (q-1)//order
    g = next(pow(g, odd, q) for g in range(2, q) if pow(g, (q-1)//2, q) != 1)
    logs = {pow(g, j, q): j for j in range(order)}

    def index(n):
        return logs[pow(n, odd, q)]

    for x in range(1, q-2):
        yield [(order, [index(p) for p in S[i]]+[(index(x+i)-index(y+i)) % order])
               for i in range(3)]


def compatible_at_two(y, ds):
    if y % 2:
        return True
    # The odd middle term determines the other start modulo 8.
    r = ((y+1)*ds[1]-1) % 8
    for i in (0, 2):
        if (r+i) % 4 == 2:
            k = y+i
            power = k & -k
            if (power.bit_length()-1 + (ds[i] % 2 == 0)) % 2 != 1:
                return False
    return True


def certify(y):
    S = [[p for p, _ in factors(y+i)] for i in range(3)]
    for q in (5, 13, 17, 41):
        surviving = set()
        for fixed in branches(y, S, q):
            opts = [lifted(S, i, fixed=fixed[i]) for i in range(3)]
            triples = [ds for ds in product(*opts) if len(set(ds)) == 3]
            surviving.update(refine(y, S, triples, fixed))
        if not surviving:
            return str(q)
        surviving = {ds for ds in surviving if compatible_at_two(y, ds)}
        if not surviving:
            return "mod 8"
    # The middle class forces x = 0 mod 8, hence x+2 = 2*5^e.
    assert y == 124998 and surviving == {(41666, 2551, 1)}
    assert ((y+1)*2551-1) % 8 == 0
    assert S[2] == [2, 5] and 251 in S[0] and 11 not in S[0]
    assert 5**6 * 2**3 == y+2
    assert pow(5, 25, 251) == 1 and pow(5, 5, 251) != 1 and pow(5, 5, 11) == 1
    return "order 25"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    unit_tests()
    rows = read_scan()
    print("Core limit", LIMIT)
    direct_check(rows)
    for case in "ABC":
        data = [(y, d, b) for c, d, b, y in rows if c == case]
        print(case, "count", len(data), "b > 1", sum(b > 1 for y, d, b in data),
              "max (y, core, b)", max(data))
    starts = sorted({y for _, _, _, y in rows})
    print("Distinct starts", len(starts), "tagged starts", len(rows))
    results = Counter(certify(y) for y in starts)
    print("First successful test", sorted(results.items()))
    print("Certified", sum(results.values()))
