"""Non-squarefree, ternary and finite-prime escape checks."""
from itertools import product
from math import gcd

from cubic_ratio import primes
from cubic_residue_controls import direct
from cubic_residues import centers, obstruction, pairs, ternary_obstruction


def direct_left(ell, q):
    # Positive powers of both factors use every assigned left prime.
    return {(ell-1)*pow(ell+1, k, q) % q for k in range(1, q+1)}


def check():
    count = 0
    for u, v in product(range(1, 22), repeat=2):
        if gcd(u, v) != 1 or u == v:
            continue
        pool = tuple(primes(abs(u-v)))
        for q in (4, 8, 9, 12, 16, 18, 25, 27, 45, 49, 63, 81, 121):
            if gcd(q, u-v) != 1:
                continue
            t = direct(pool, q)
            ps = tuple(primes(q))
            expected = {(m, n) for m in t for n in t
                        if (u*n - v*m**3) % q == 0
                        and all((m%p == 0) == (n%p == 0)
                                and (u*v%p != 0 or m%p == 0) for p in ps)}
            assert pairs(u, v, q) == expected
            assert bool(expected) == (obstruction(u, v, (q,)) is None)
            count += 1
    print(count, "non-squarefree comparisons")
    # Same prime support need not mean equal truncated valuations.
    assert (3, 0) in pairs(1, 3, 9)
    for d in range(3, 26, 2):
        q = (3**d-1)//2
        assert centers((3,), q) == {2}
        assert ternary_obstruction(10, 1, (d,)) == q
        assert not pairs(10, 1, q)
        assert ternary_obstruction(4, 1, (d,)) is None
        assert pairs(4, 1, q) == {(2, 2)}
    for j, h in product(range(1, 4), range(3)):
        delta = 9*727**j*1453
        v = 1+121*delta*h
        u = v+delta
        assert pairs(u, v, 11) == {(4, 2)}
        assert obstruction(u, v, (11, 121)) == 121
        assert ternary_obstruction(u, v, (5,)) == 121
    print("ternary degrees 3 through 25 and mod 121 family passed")
    for ell, moduli in [(4, (4, 8, 16, 128)), (60, (8, 9, 25, 72, 675, 1800))]:
        for q in moduli:
            r = 7 if ell == 4 else 11
            assert gcd(r, q*(ell**2-1)) == 1
            assert q-1 in direct_left(ell, q)
            assert any(pow(r, k, q) == 1 for k in range(1, q+1))
            for h in (0, 1):
                delta = ell**2-1
                v = 1+delta*h
                assert (0, 0) in pairs(v+delta, v, q)
                delta *= r
                v = 1+delta*h
                assert (0, 0) in pairs(v+delta, v, q)
    print("finite-prime escape controls passed")


if __name__ == "__main__":
    check()
