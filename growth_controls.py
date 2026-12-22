"""Reproduce the growth screen with independent small assignments and real matches."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt, prod
import sys

from cubic_ratio import primes
from endpoint_parity import classes
from growth_screen import growth_pairs, obstruction


def brute(u, v, r):
    # Assign every odd prime to one side or neither. Enumerate the actual
    # squareclasses of products of the other primes, without Euler's criterion.
    P = tuple(primes(abs(u-v)))
    odd = tuple(p for p in P if p != 2)
    squares = {p: {i*i % p for i in range(1, p)} for p in P}
    out = set()

    def possible(p, side, sign):
        if r % p == 0:
            return (u-v) % (p*p) == 0
        z = sign*(u-v)
        while z % p == 0:
            z //= p
        values = {1}
        for q in side - {p}:
            values |= {a*q % p for a in values}
        return any(z % p == r*v*a*b % p for a in values for b in squares[p])

    for flags in product((-1, 0, 1), repeat=len(odd)):
        sides = [{p for p, f in zip(odd, flags) if f == s} | ({2} & set(P))
                 for s in (1, -1)]
        for p, q in product(*sides):
            if p != q and possible(p, sides[0], 1) and possible(q, sides[1], -1):
                out.add((p, q))
    return out


def small():
    for r in (1, 3, 5, 9):
        counts = Counter()
        for u, v in product(range(1, 151), repeat=2):
            if u == v or gcd(u, v) != 1:
                continue
            got = set(growth_pairs(u, v, r))
            assert got == brute(u, v, r), (u, v, r)
            counts[bool(got)] += 1
        print("r", r, "compared", sum(counts.values()), "excluded", counts[False])
    for args in ((1, 1, 3), (2, 4, 3), (0, 1, 3), (3, 1, 2), (3, 1, -1)):
        try:
            obstruction(*args)
        except ValueError:
            continue
        raise AssertionError(args)


def vp(z, p):
    e = 0
    while z % p == 0:
        z //= p
        e += 1
    return e


def real():
    groups = defaultdict(list)
    for m in range(2, 100002):
        groups[tuple(primes(m-1)), tuple(primes(m+1))].append(m)
    count = tests = checks = 0
    for (L, R), values in groups.items():
        for m, n in combinations(values, 2):
            count += 1
            A = {p for p in L if vp(n-1, p) > vp(m-1, p)}
            B = {p for p in R if vp(n+1, p) > vp(m+1, p)}
            assert A and B and not A & B
            for r in (1, 3, 5):
                g = gcd(m**r, n)
                u, v = m**r//g, n//g
                assert set(product(A, B)) <= set(growth_pairs(u, v, r))
                tests += 1
                for sign, side in ((1, A), (-1, B)):
                    for p in side:
                        a = vp(m-sign, p)
                        if r % p:
                            assert a == vp(abs(u-v), p)
                            assert (sign*(u-v)-r*v*(m-sign)) % (p**(a+1)) == 0
                            checks += 1
                        else:
                            assert vp(abs(u-v), p) > a
    assert count == 17
    print("ordered endpoint matches", count, "ratios", tests, "unit checks", checks)



def local_family():
    # k=2, S={2,3}. Keep a single ordered support for all four states.
    P = (239, 569, 1721, 113, 2417, 18257, 20177, 33569, 213953)
    w, a, b, *tail = P
    L, R = tail[:3], tail[3:]
    D = prod(P)
    assert tuple(primes(D)) == tuple(sorted(P))
    assert w % 16 == 15 and w % 3 == 2
    assert all(p % 24 == 17 for p in P[1:])
    assert a % 16 == b % 16 == 9 and all(p % 16 == 1 for p in tail)
    assert all(p*p % 9 != 1 for p in (a, b))
    assert all(pow(p, q//2, q) == 1 for p in P for q in P if p != q)
    modulus = 2**8 * 3**4

    def lifts(base, generator, target):
        values = {base * pow(generator, 2*j, modulus) % modulus
                  for j in range(16 * 27)}
        return target % modulus in values

    retained = set(classes(P, (2, 3)))
    count = 0
    for bits in product((0, 1), repeat=len(L)):
        if sum(bits) % 2:
            continue
        assert w*prod((p*q)**e for p, q, e in zip(L, R, bits)) in retained
        left = w*a*a*prod(p**(e or 2) for p, e in zip(L, bits))
        right = b*b*prod(p**(e or 2) for p, e in zip(R, bits))
        assert lifts(left, a, -1) and lifts(right, b, 1)
        count += 1
    assert count == 4
    t = 6*(D+1)
    for u, v in ((((D+1)//2)**2, ((D-1)//2)**2), (t*t+D, t*t)):
        assert u-v == D and gcd(u, v) == 1 and u*v % 6 == 0
        assert obstruction(u, v)
    assert t*t < t*t+D < (t+1)**2
    print("shared local classes", count, "modulus", modulus, "both ratios excluded")


def examples(shared=False):
    P = (7, 113, 233, 809, 2129)
    assert all(p % 24 == 17 and all(pow(q, p//2, p) == 1 for q in P if p != q)
               for p in P[1:])
    for u, v, size in ((28030052**2, 28024389**2, 4), (317436299387, 4, 16),
                       (2131127, 12, 2)):
        pool = tuple(primes(u-v))
        B = tuple(sorted(set(primes(u)) | set(primes(v))))
        assert prod(pool) == u-v
        if size != 2:
            assert pool == P and isqrt(v)**2 == v
        assert (isqrt(u*v)**2 == u*v) == (size == 4)
        assert len(set(classes(pool, B))) == size
        assert obstruction(u, v)
        print("ratio", u, v, "mandatory", B, "PR 9 classes", size, "growth pairs 0")
        if shared:
            import shared_residues
            pair = shared_residues.witness(pool, B)
            assert pair
            print("shared ordered masks", [(s.left, s.right) for s in pair])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    small()
    real()
    local_family()
    examples("--shared" in sys.argv)
