"""Independent arithmetic tests for Moves97, Peel97 and Force97.

The two-position experiment tests an implication with genuine positive
examples. It is not a new exclusion range for the three-position question.
"""
from functools import lru_cache
from math import gcd, lcm, prod


@lru_cache(None)
def factors(n):
    assert n > 0
    d = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            d[p] = d.get(p, 0) + 1
        p += 1
    if n > 1:
        d[n] = 1
    return d


def radicals(limit):
    r = [1] * (limit+1)
    for p in range(2, limit+1):
        if r[p] == 1:
            for n in range(p, limit+1, p):
                r[n] *= p
    return r


@lru_cache(None)
def order(x, modulus):
    assert modulus > 1 and gcd(x, modulus) == 1
    a = prod((p-1)*p**(v-1) for p, v in factors(modulus).items())
    for p in factors(a):
        while a % p == 0 and pow(x, a//p, modulus) == 1:
            a //= p
    assert pow(x, a, modulus) == 1
    return a


def solve(F, b):
    g = gcd(b, F)
    L, B = F//g, b//g
    v = factors(B)
    moves = set()
    for p in factors(b):
        if L % p == 0:
            continue
        k = 1
        while p**k <= B:
            if k <= v.get(p, 0) or p**(k+v.get(p, 0)) + L <= B:
                moves.add((p, k))
            k += 1
    # A failed implication modulo l fails modulo a prime power in l.
    # Among exponents killing all alternative bases, their lcm of
    # orders is the smallest, and divides every other such exponent.
    moduli = [r**j for r, u in factors(L).items() for j in range(1, u+1)]
    rounds = 0
    while True:
        bad = set()
        for p, k in moves:
            for l in moduli:
                e = lcm(*(order(pow(r, j, l), l) for r, j in moves if r != p))
                if pow(p, k*e, l) != 1:
                    bad.add((p, k))
                    break
        if not bad:
            break
        moves -= bad
        rounds += 1
    lift = 1
    for p, u in factors(b).items():
        cap = max((k for q, k in moves if q == p and k <= v.get(q, 0)), default=0)
        lift *= p**(u-cap)
    return moves, lift, rounds


def iterate(y, F, width, witnesses):
    history = [F]
    while F < y:
        for x in witnesses:
            assert (y-x) % F == 0
        updates = []
        for i in range(width):
            b = y+i
            moves, lift, _ = solve(F, b)
            for x in witnesses:
                a = x+i
                assert factors(a).keys() == factors(b).keys()
                assert (y-x) % lift == 0
                for p, u in factors(b).items():
                    k = abs(u-factors(a)[p])
                    assert k == 0 or (p, k) in moves
            updates.append(lift)
        H = lcm(F, *updates)
        if H == F:
            break
        F = H
        history.append(H)
    assert not witnesses or history[-1] < y
    return history


def location(y, i):
    if i == 1:
        return y % 30 == 0 or (y+2) % 30 == 0
    return (y+1) % 120 == 0 or (y+2-i) % 24 == 0


def upper_test(y):
    """Apply the upper-only test to three positions. True means undecided."""
    assert y >= 2
    R = prod(set().union(*(factors(y+i) for i in range(3))))
    F = iterate(y, R, 3, [])[-1]
    if F >= y:
        return False
    odd = []
    for i in range(3):
        b = y+i
        B = b//gcd(b, F)
        moves, _, _ = solve(F, b)
        if not any(B % p**k == 0 for p, k in moves):
            return False
        odd.append({p for p, k in moves if p != 2 and k % 2})
    return any(p >= 11 and (location(y, i) or any(
        i != j and other - {p} for j, other in enumerate(odd)))
        for i, group in enumerate(odd) for p in group)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    limit = 1_000_000
    R = radicals(limit+1)
    rows = refused = 0
    pairs = []
    chains = {}
    for y in range(2, limit+1):
        F = R[y]*R[y+1]
        if F >= y:
            continue
        assert F == prod(factors(y))*prod(factors(y+1))
        rows += 1
        witnesses = [x for x in range(y-F, 0, -F) if R[x] == R[y] and R[x+1] == R[y+1]]
        pairs.extend((x, y) for x in witnesses)
        chain = iterate(y, F, 2, witnesses)
        chains[y] = chain
        refused += chain[-1] >= y
    print(f'Two positions, upper start through {limit}')
    print(f'{rows} upper starts with radical below y')
    print(f'{refused} ruled out by the forced divisor reaching y or more')
    print(f'{rows-refused} pass this necessary test')
    print(f'{len(pairs)} actual matching pairs by direct progression search')
    print(pairs)
    for y in (5831, 1215, 180224, 4374):
        print(f'y = {y}, divisors {chains[y]}')
    assert chains[5831] == [714, 2142, 104958]
    assert chains[1215] == [570, 1140]
    assert (75, 1215) in pairs
    assert chains[4374] == [210, 1050] and all(y != 4374 for _, y in pairs)
    assert (rows, refused) == (135, 104)
    # No upper start in this small range even passes the initial triple radical bound.
    assert not any(upper_test(y) for y in range(2, 10001))
    assert all(lcm(R[y], R[y+1], R[y+2]) >= y for y in range(2, 10001))
    # Direct comparison of the closed iteration with every pair in the search.
    assert pairs == sorted([(75, 1215)] +
                           [(2**h-2, 2**h*(2**h-2)) for h in range(2, 10)],
                           key=lambda pair: pair[1])
    print('PASS')


if __name__ == '__main__':
    main()
