"""Finite elimination of the second disjunct of fixedEndpointOdd109.

This is an external exhaustive enumeration, not a Lean theorem.
Only Python's standard library is needed. The two local tests are independent.
"""

from itertools import product
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def initial(u, a, b):
    q = (3 * pow(2, u, 5) + 1) % 5
    return q in (2, 3) and pow(q, a, 5) in (1, 4) and b % 2 == 1


def nine(u, a, b):
    q = (3 * pow(2, u, 9) + 1) % 9
    return (2 * pow(q, b, 9) + pow(q, a, 9)) % 9 == 0


def local(p, u, a, b):
    # The prime test is exactly localOdd109 in FixedOdd109.lean.
    # Exponents a,b are positive even if their residues are zero.
    q = (3 * pow(2, u, p) + 1) % p
    if q == 0:
        k, center = 0, 0
    else:
        k, center = pow(q, a, p), pow(q, b, p)
    if q == 0 and p % 8 not in (1, 7):
        return False
    lhs = (2 * center + k) % p
    for z in range(p):
        z2 = z * z % p
        if lhs != (k + 2) * z2 % p:
            continue
        if (z * center) ** 2 % p == 1 and z2 != 1:
            continue
        if z2 == 1 and (k + 3) % p:
            continue
        return True
    return False


def euler(p, u, a, b):
    # Compute the required square directly by division and Euler's criterion.
    q = (3 * pow(2, u, p) + 1) % p
    if q == 0:
        return p % 8 in (1, 7)  # z = 0
    k, center = pow(q, a, p), pow(q, b, p)
    rhs = (2 * center + k) % p
    if rhs == 0:
        return True  # z = 0
    if (k + 2) % p == 0:
        return False
    square = rhs * pow(k + 2, -1, p) % p
    if square == 1:
        return (k + 3) % p == 0
    if square * center * center % p == 1:
        return False
    return pow(square, p // 2, p) == 1


def main():
    # m is a common period for u,a,b. For a prime p, use p-1 | m
    # and Fermat for the nonzero bases. Modulo 9 both bases are units.
    m = 4
    rows = [r for r in product(range(m), repeat=3) if initial(*r)]
    print("period, tests, survivors")
    print(m, [5], len(rows))
    checked = 0
    for n in (12, 60, 180, 360, 720, 5040, 10080, 20160, 40320):
        assert n % m == 0
        rows = [r for s in rows for r in product(*(range(v, n, m) for v in s))]
        if n == 12:
            assert n % 6 == 0
            rows = [r for r in rows if nine(*r)]
        primes = [p for p in range(7, min(n + 2, 2690), 2)
                  if n % (p - 1) == 0 and m % (p - 1) and prime(p)]
        for p in primes:
            kept = []
            for r in rows:
                check = local(p, *r)
                if check != euler(p, *r):
                    raise AssertionError((p, r))
                checked += 1
                if check:
                    kept.append(r)
            rows = kept
        m = n
        print(m, ([9] if m == 12 else []) + primes, len(rows))
    if rows:
        raise AssertionError(rows)
    print("Agreed on", checked, "local tests. No surviving residue triples.")


if __name__ == "__main__":
    main()
