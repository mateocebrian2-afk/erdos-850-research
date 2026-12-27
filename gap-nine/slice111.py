"""PR 111 partial cross-check. Standard-library Python, exact integers only."""
from math import gcd, isqrt, prod

D_MAX = 1 << 16
M_LIMIT = 1 << 128
MOD = 1_000_000_007


def fields(limit):
    """Squarefree D by trial over all possible square divisors."""
    for d in range(2, limit + 1):
        if all(d % (j * j) for j in range(2, isqrt(d) + 1)):
            yield d


def pell(d, limit):
    """All positive u^2 - d v^2 = 1 with u < limit by Farey neighbors."""
    s = isqrt(d)
    a, b, c, f = s, 1, s + 1, 1
    if c < limit and c * c - d == 1:
        yield c, f
    while a + c < limit:
        # Advance a full run of mediants on one side of sqrt(d).
        w = a * c - d * b * f
        if (a + c)**2 < d * (b + f)**2:
            steps = (s - w) // (c * c - d * f * f)
            a, b = a + steps * c, b + steps * f
        else:
            steps = (s + w) // (d * b * b - a * a)
            c, f = c + steps * a, f + steps * b
            if c < limit and c * c - d * f * f == 1:
                yield c, f
        assert steps >= 1 and b * c - a * f == 1
        assert a*a < d*b*b and c*c > d*f*f


def prime_blocks(limit):
    """Odd primes packed in squarefree products, with a final sentinel."""
    live = bytearray([1]) * (limit + 1)
    for k in range(2, isqrt(limit) + 1):
        if live[k]:
            live[k*k::k] = bytes((limit - k*k) // k + 1)
    primes = [i for i in range(3, limit + 1, 2) if live[i]]
    start = 0
    while start < len(primes):
        end = start + (16 if start < 256 else 128)
        yield primes[start], prod(primes[start:end])
        start = end
    yield limit + 1, 1


def remove(n, product):
    """Remove all powers of primes dividing product."""
    g = gcd(n, product)
    while g != 1:
        n //= g
        g = gcd(n, g)
    return n


def radical(n, blocks):
    """Exact radical of an odd integer below 2^65."""
    assert 0 < n < 1 << 65 and n % 2
    r = 1
    for p, block in blocks:
        if p**3 > n:
            z = isqrt(n)
            return r * (z if z*z == n else n)
        g = gcd(n, block)
        if g > 1:
            r *= g
            n = remove(n, g)
    raise ArithmeticError("prime blocks exhausted")


def base_radical(d, u, v, blocks):
    # All primes in 2*d*v belong to the triple for every center from u.
    base = d if d % 2 == 0 else 2*d
    t = remove(v, base)
    x = gcd(t, u - 1)
    y = t // x
    assert (u - 1) % (x*x) == (u + 1) % (y*y) == 0
    assert gcd(x, y) == gcd(x*y, base) == 1
    return base * radical(x, blocks) * radical(y, blocks)


def possible_power(t, lo, hi):
    """Can t equal b^e for ANY integer lo <= b < hi and e >= 2?"""
    power, e = lo * lo, 2
    while power <= t:
        if (hi - 1)**e >= t:
            left, right = lo, hi - 1
            while left < right:
                mid = (left + right) // 2
                if mid**e < t:
                    left = mid + 1
                else:
                    right = mid
            if left**e == t:
                return True
        power *= lo
        e += 1
    return False


def certify(m, third, base, blocks):
    """Return stage of success, or fail explicitly at the sentinel."""
    if base >= m:
        return 0
    t = remove(third, 2)
    assert gcd(t, base) == 1
    r = base
    for p, block in blocks:
        need = (m + r - 1) // r
        if need <= 1 or (t > 1 and p >= need):
            return 1
        if t < need:
            break
        if p*p >= need and not possible_power(t, p, need):
            return 2
        g = gcd(t, block)
        if g > 1:
            r *= g
            t = remove(t, g)
    raise ArithmeticError(("uncertified", m, third, base, r, t))


def centers(u):
    yield u, u
    if u % 2:
        yield (u - 1) // 2, (u - 3) // 2
        yield (u + 1) // 2, (u + 3) // 2


def sanity(blocks):
    # A direct scan in a short range tests both runs and initial endpoints.
    primes = list(small_primes(4096))
    for d in fields(512):
        actual = list(pell(d, 4096))
        expected = []
        for v in range(1, isqrt((4096**2 - 1) // d) + 1):
            u = isqrt(d*v*v + 1)
            if u < 4096 and u*u - d*v*v == 1:
                expected.append((u, v))
        assert actual == expected
        for u, v in actual:
            for m, third in centers(u):
                if m >= 3:
                    pair = m*(m-1)*(m+1)//third
                    assert base_radical(d, u, v, blocks) == prod(
                        prime for prime in primes
                        if (2*pair) % prime == 0)
    # Test the exclusion used in the third-entry certificate by enumeration.
    for lo, hi in [(3, 5), (3, 9), (7, 45), (29, 650)]:
        powers = set()
        for b in range(lo, hi):
            n = b*b
            while n < 4096:
                powers.add(n)
                n *= b
        for t in range(1, 4096):
            assert possible_power(t, lo, hi) == (t in powers)


def small_primes(limit):
    for p in range(2, limit + 1):
        if all(p % j for j in range(2, isqrt(p) + 1)):
            yield p


def small_records(limit):
    """Direct scan of all three pairs, independent of the Pell generator."""
    squarefree = list(range(limit + 1))
    for j in range(2, isqrt(limit) + 1):
        square = j*j
        for n in range(square, limit + 1, square):
            while squarefree[n] % square == 0:
                squarefree[n] //= square
    records = []
    for m in range(3, limit):
        for h in (-1, 0, 1):
            a, b = [squarefree[m + j] for j in (-1, 0, 1) if j != h]
            d = a*b // gcd(a, b)**2
            if d <= D_MAX:
                records.append((m, m + h, d))
    return records


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    blocks = list(prime_blocks(1 << 22))
    sanity(blocks)
    counts = [0, 0, 0]
    nd = solutions = checksum = 0
    distinct = set()
    short = []
    for d in fields(D_MAX):
        nd += 1
        for u, v in pell(d, 2*M_LIMIT):
            assert u*u - d*v*v == 1 and 1 < u < 2*M_LIMIT and v > 0
            solutions += 1
            base = base_radical(d, u, v, blocks)
            for m, third in centers(u):
                if 3 <= m < M_LIMIT:
                    assert 4*m*(m-1)*(m+1) == d*v*v*third*(4 if m == u else 1)
                    if m < 4096:
                        short.append((m, third, d))
                    counts[certify(m, third, base, blocks)] += 1
                    distinct.add(m)
                    checksum = (checksum + m) % MOD
    assert sorted(short) == small_records(4096)
    print(f"direct scan 3 <= M < 4096 matched {len(short)} records")
    print(f"2 <= D <= {D_MAX} squarefree | 3 <= M < 2^128 | u < 2^129")
    print(f"fields {nd} | solutions {solutions} | records {sum(counts)}")
    print(f"distinct centers {len(distinct)} | sum of records mod {MOD} = {checksum}")
    print(f"base {counts[0]} | direct {counts[1]} | power exclusion {counts[2]}")
    print("unresolved 0")


if __name__ == "__main__":
    main()
