"""Finite controls for SPLIT_DENSITY.md. Python 3.9+, no dependencies."""
from fractions import Fraction as F
from itertools import product
from math import gcd

ROWS = ((0, 1, 2, 1, 1, -1), (1, 2, 0, 1, 1, 2), (0, 2, 1, 2, 2, 2))


def symbol(a, p):
    s = pow(a, (p - 1) // 2, p)
    return -1 if s == p - 1 else s


def primes(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        yield n


def sf(n):
    r = 1
    for p in primes(n):
        while n % p == 0:
            n //= p
            r = r * p if r % p else r // p
    return r


def special_controls():
    # Identity starts are positive controls for the local split only.
    for i, j, k, g, c, psi in ROWS:
        hits = [0, 0, 0, 0, 0]
        for v in range(2, 2001):
            y = c * v * v - j
            a, b = sf(v - 1), sf(v + 1)
            alpha, beta = gcd(a, 2), gcd(b, 2)
            A, B = a // alpha, b // beta
            C, rem = divmod(y + i, A * B)
            if v <= 200:
                assert split_possible(y, (i, j, k, g, c, psi), {1},
                                      [tuple(primes(y+t)) for t in range(3)])
            assert rem == 0 and gcd(A, B) == 1
            assert y + i == g * (v * v - 1)
            assert sf(C) // gcd(sf(C), 2) == 1  # identity quotient
            for p in primes(y + i):
                if p < 5:
                    continue
                left, right = symbol(-2 * a, p), symbol(2 * b, p)
                assert left == 1 or right == 1
                if A % p == 0:
                    assert right == 1
                    hits[0] += 1
                if B % p == 0:
                    assert left == 1
                    hits[1] += 1
                if C % p == 0:
                    hits[2] += 1
                    if A % p and left != 1:
                        assert B % p and right == 1
                    if B % p and right != 1:
                        assert A % p and left == 1
            for t in (j, k):
                for p in primes(y + t):
                    if p < 5:
                        continue
                    hits[3 + (t == k)] += 1
                    if t == j:
                        assert symbol(-a, p) == symbol(b, p) == 1
                        assert symbol(-alpha * (i-j) * B * C, p) == 1
                        assert symbol(beta * (i-j) * A * C, p) == 1
                    else:
                        assert symbol(psi, p) == symbol((i-k) * g * a * b, p) == 1
                        assert symbol(g * alpha * beta * C, p) == 1
        assert min(hits) > 0
        print("local controls", (i, j, k), "A B C j k", *hits)


def signs():
    # Expand the three local indicators by exact Fourier inversion on signs.
    # Indices are (-1/q), (2/q), (first/q), (second/q).
    cases = 0
    inputs = list(product((-1, 1), repeat=4))
    for i, j, k, g, c, psi in ROWS:
        for alpha, beta, pair in product((1, 2), (1, 2), ("AB", "AC", "BC")):
            values = []
            for minus, two, u, w in inputs:
                s = {1: 1, -1: minus, 2: two, -2: minus * two}
                if pair == "AB":
                    a, b = s[alpha]*u, s[beta]*w
                    wi = (minus*two*a == 1 or two*b == 1)
                    wk = s[psi] == 1 and s[i-k]*s[g]*a*b == 1
                else:
                    if pair == "AC":
                        a, b = s[alpha]*u, s[beta]*s[i-j]*u*w
                        wi = minus*two*a == 1
                    else:
                        a, b = s[alpha]*s[i-j]*u*w, s[beta]*u
                        wi = two*b == 1
                    wk = s[psi] == 1 and s[g]*s[alpha]*s[beta]*w == 1
                wj = minus*a == b == 1
                values.append(wi + wj + wk)
            for mask in product((0, 1), repeat=4):
                z = sum(v * (-1)**sum(bit for bit, sign in zip(mask, x) if sign < 0)
                        for x, v in zip(inputs, values))
                coef = F(z, 16)
                if any(mask):
                    assert coef >= 0
                else:
                    assert coef == (F(5, 4) if pair == "AB" else 1)
            cases += 1
    print("nonnegative expansions", cases)


def reciprocal_controls():
    pairs = 0
    for i, j, k in ((0, 1, 2), (1, 2, 0), (0, 2, 1)):
        for x in range(1, 5001):
            sets = []
            for t in (i, j):
                n = x + t
                ds = [1]
                for p in primes(n):
                    ds += [p * d for d in ds]
                tests = [(s, p) for s in range(3) if s != t
                         for p in primes(x+s) if p != 2]
                possible = []
                for d in ds[1:]:
                    if not all(symbol(d, p) == 1 for s, p in tests):
                        continue
                    m = min(d, n // d)
                    if sf(m) in (1, 2):
                        continue
                    for s, p in tests:
                        assert symbol(m if m == d else (t-s)*m, p) == 1
                    possible.append(m)
                sets.append(possible)
            for m, n in product(*sets):
                assert gcd(m, n) in (1, 2)
                assert sf(m*n) not in (1, 2)
                pairs += 1
    assert pairs
    print("ordinary pairs through 5000", pairs)


def split_possible(x, row, ds, factors):
    """Test the split at odd primes, with all possible squarefree parts."""
    i, j, k, g, c, psi = row
    if any(symbol(psi, q) != 1 for q in factors[k] if q > 2):
        return False
    odd = [q for q in factors[i] if q > 2]
    for choice in product((0, 1, 2), repeat=len(odd)):
        A = B = 1
        for p, tag in zip(odd, choice):
            if tag == 1:
                A *= p
            if tag == 2:
                B *= p
        C = (x+i) // (A*B)
        for alpha, beta in product((1, 2), repeat=2):
            a, b = alpha*A, beta*B
            if sf(g*alpha*beta*C) not in ds:
                continue
            if any(symbol(-a, q) != 1 or symbol(b, q) != 1
                   for q in factors[j] if q > 2):
                continue
            if any(symbol((i-k)*g*a*b, q) != 1 for q in factors[k] if q > 2):
                continue
            if all(symbol(-2*a, q) == 1 or symbol(2*b, q) == 1 for q in odd):
                return True
    return False


def screen(limit=100000):
    from math import isqrt
    factors = [tuple(primes(n)) for n in range(1, limit+3)]
    basic = tested = removed = 0
    for x in range(1, limit+1):
        ps = factors[x-1:x+2]
        ordinary = [[], [], []]
        special = []
        for t in range(3):
            ds = [1]
            for p in ps[t]:
                ds += [p * d for d in ds]
            tests = [p for s in range(3) if s != t for p in ps[s] if p > 2]
            for d in ds[1:]:
                if not all(symbol(d, q) == 1 for q in tests):
                    continue
                m = (x+t)//d
                rows = [r for r in ROWS if r[1] == t and m < d
                        and isqrt(r[4]*m)**2 == r[4]*m]
                assert len(rows) <= 1
                if rows:
                    special.extend(rows)
                else:
                    ordinary[t].append(d)
        positions = {t for t in range(3) if ordinary[t]} | {r[1] for r in special}
        if len(positions) < 2:
            continue
        basic += 1
        # Other configurations are accepted without a new test.
        if sum(map(bool, ordinary)) >= 2 or len({r[1] for r in special}) >= 2:
            continue
        if any(ordinary[r[2]] for r in special):
            continue
        assert special and all(ordinary[r[0]] for r in special)
        tested += 1
        if not any(split_possible(x, r, ordinary[r[0]], ps) for r in special):
            removed += 1
    print("limit, basic, split tested, removed, remaining",
          limit, basic, tested, removed, basic-removed)
    if limit == 100000:
        assert basic == 28149


def exponents():
    for s in (F(r, 1000) for r in range(1001)):
        assert -F(7, 4) + s <= -F(3, 4)
        assert -F(7, 4)*s + 2*s - 1 <= -F(3, 4)
    for local, cost in ((F(5, 4), 1), (1, F(5, 4)), (F(7, 4), F(1, 2)), (F(5, 4), 1)):
        assert local - 3 + cost == -F(3, 4)
    print("exponent checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    special_controls()
    signs()
    reciprocal_controls()
    exponents()
    screen()
