"""Non-vacuous controls using partial matches, not hypothetical triples."""
from math import gcd, prod
from cubic_ratio import candidates, primes, solutions, possible_primes


def valuation(z, p):
    assert z > 0
    e = 0
    while z % p == 0:
        e += 1
        z //= p
    return e


def check():
    support = [frozenset()] + [frozenset(primes(z)) for z in range(1, 2002)]
    checked = tails = 0
    for m in range(2, 201):
        for n in range(m+1, 2001):
            if support[m] != support[n]:
                continue
            checked += 1
            g = gcd(m**3, n)
            u, v = m**3//g, n//g
            assert set(primes(u*v)) <= support[m]
            if u == v:
                assert support[m-1] != support[n-1]
                continue
            d = gcd(n-m, m**3-m)
            a, b = (n-m)//d, (m**3-m)//d
            assert abs(u-v)*a < abs(b-a)*v
            tails += v > 1
            assert set(primes(v)) <= set(possible_primes(a, b))
            for p in primes(v):
                assert valuation(abs(b-a), p) == 2*valuation(m, p)
            for i in (-1, 1):
                if support[m+i] == support[n+i]:
                    assert (u-v) % prod(support[m+i]) == 0
    print(checked, "center matches,", tails, "with nonintegral cubic ratio")

    count = 0
    for u in range(1, 41):
        for v in range(1, 41):
            if u == v or gcd(u, v) != 1:
                continue
            P = set(primes(abs(u-v)))
            B = set(primes(u*v))
            expected = set()
            for m in range(2, 201):
                if not (support[m-1] | support[m+1]) <= P:
                    continue
                n, r = divmod(v*m**3, u)
                if not r and n > m and all(m%p == n%p == 0 for p in B):
                    expected.add((m, n))
            actual = list(candidates(u, v))
            assert len(actual) == len(set(actual))
            assert {pair for pair in actual if pair[0] <= 200} == expected
            count += len(expected)
    assert count > 0
    assert not list(possible_primes(11, 2))  # 11 mod 3 is a nonsquare
    assert list(possible_primes(10, 1)) == [3]
    print(count, "bounded candidates matched direct enumeration")
    assert (3, 81) in list(candidates(1, 3))
    assert not list(solutions(1, 3))
    assert not list(solutions(1, 1))


if __name__ == "__main__":
    check()
