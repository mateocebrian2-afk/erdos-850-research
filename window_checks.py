"""Finite controls for EXPONENT_WINDOWS.md, Python 3.8+, no dependencies."""

from math import gcd


def factors(n):
    assert n > 0
    out = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def check_prime(q, d):
    assert factors(q) == [q] and (q - 1) % d == 0
    R = (q - 1) // d
    assert gcd(d, R) == 1 and len(factors(R)) == len(set(factors(R)))
    return R


def order_check(z, m, q):
    assert pow(z, m, q) == 1
    for p in set(factors(m)):
        assert pow(z, m // p, q) != 1


def exponent_hits(base, value, q):
    """Enumerate all exponents mod q-1, separately from the order test."""
    x = 1
    out = []
    for e in range(q - 1):
        if x == value:
            out.append(e)
        x = x * base % q
    assert out and x == 1
    return out


def triple_check():
    # Coordinates 2^a, 3^b, 2^c. Assume only a=1 mod the listed R's.
    needed = set()
    forced_b = 1
    for q, d, m in [(174121, 120, 5), (5283961, 264, 11), (6361, 24, 12)]:
        R = check_prime(q, d)
        needed.update(factors(R))
        assert pow(2, R, q) == 1
        order_check(pow(3, R, q), m, q)
        # a=1 mod R forces 2^a=2, hence 3^b=3 mod q.
        assert all(e % m == 1 for e in exponent_hits(3, 3, q))
        forced_b *= m // gcd(forced_b, m)
        print(f"q={q}, R={R}, a=1 mod R forces b=1 mod {m}")
    q = 1321
    R = check_prime(q, 24)
    assert forced_b % R == 0 and forced_b % 12 == 0
    assert pow(3, R, q) == 1
    order_check(pow(2, R, q), 12, q)
    # Now b=1 mod R, so the first and last values must be 2 and 4.
    for j in (1, 2):
        assert all(e % 12 == j for e in exponent_hits(2, 2**j, q))
    print(f"q={q}, R={R}, b=1 mod R forces a=1 and c=2 mod 12")
    print("Sufficient first-coordinate agreement primes:", sorted(needed))


def root_check():
    # Compare 2^a to sqrt(2), with neighbor 3^b.
    q = 12841
    R = check_prime(q, 24 * 5)
    assert R == 107 and pow(2, 5 * R, q) == 1
    # If 2a=1 mod 5 and mod 107, this is the unique possible value.
    u = pow(2, (5 * R + 1) // 2, q)
    assert u * u % q == 2 and u == 424
    assert pow(3, (q - 1) // 5, q) == 1
    assert pow(u + 1, (q - 1) // 5, q) == 6051
    left = {pow(2, a, q) for a in range(q - 1) if (2*a - 1) % (5*R) == 0}
    right = {pow(3, b, q) for b in range(q - 1)}
    assert left == {u} and u + 1 not in right
    print(f"q={q}, sqrt(2) comparison forces disagreement at 5 or {R}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    triple_check()
    root_check()
