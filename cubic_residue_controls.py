"""Small independent checks for the joint residue sieve."""
from itertools import product
from math import gcd

from cubic_ratio import primes
from cubic_residues import centers, obstruction, pairs, filtered_solutions


def direct(pool, q):
    # Independent exhaustive enumeration of products of cyclic subgroups.
    powers = [{pow(p, e, q) for e in range(q)} for p in pool]
    h = {1}
    for group in powers:
        h = {i*j % q for i in h for j in group}
    return {i for i in range(q) if (i-1) % q in h and (i+1) % q in h}


def check():
    count = rejected = 0
    for u, v in product(range(1, 41), repeat=2):
        if gcd(u, v) != 1 or u == v:
            continue
        pool = tuple(primes(abs(u-v)))
        for q in (2, 3, 5, 6, 7, 11, 13, 15, 21, 35, 55, 91):
            if gcd(q, u-v) != 1:
                continue
            t = direct(pool, q)
            assert t == centers(pool, q)
            expected = {(m, n) for m in t for n in t
                        if (u*n - v*m**3) % q == 0
                        and all((m%p == 0) == (n%p == 0)
                                and (u*v%p != 0 or m%p == 0)
                                for p in primes(q))}
            assert expected == pairs(u, v, q)
            assert (obstruction(u, v, (q,)) is None) == bool(expected)
            count += 1
            rejected += not expected
    print(count, "local comparisons,", rejected, "empty")
    t = centers((2,), 55)
    assert t == {3, 8, 15, 17, 27, 33, 35}
    bad = [k for k in range(55) if gcd(k, 55) == 1
           and not any((k*n-m**3) % 55 == 0 for m in t for n in t)]
    assert bad == [3, 7, 8, 12, 17, 18, 23, 28, 31, 36, 41, 42, 47, 51, 52, 53]
    for v in (1, 111, 221):
        delta = 62*331*661
        u = v+delta
        assert gcd(u, v) == 1
        assert pairs(u, v, 5) and pairs(u, v, 11)
        assert not pairs(u, v, 55)
        assert list(filtered_solutions(u, v, moduli=(55,))) == []
    for j, h in product(range(1, 4), range(3)):
        delta = 62*331**j*661
        v = 1+55*delta*h
        assert obstruction(v+delta, v, (5, 11, 55)) == 55
    print("joint mod 55 obstruction checked in both branches")
    # Keep a genuine relaxed positive pair, including a non-unit center.
    assert (3, 81 % 39) in pairs(1, 3, 39)
    assert (3, 81 % 55) not in pairs(1, 3, 55)
    for q in (1, 4, 9):
        try:
            pairs(1, 2, q)
        except ValueError:
            continue
        raise AssertionError(q)


if __name__ == "__main__":
    check()
