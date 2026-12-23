"""Uniform exponent-difference sieve for the case 4 p^h. Python 3.10+."""
from functools import lru_cache
from itertools import product
from math import gcd, prod


N = 5040
EVEN = ((1 << N)-1)//3


@lru_cache(None)
def primes(n):
    assert n > 0
    p, out = 2, []
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return tuple(out)


@lru_cache(None)
def logs(l):
    table = {}
    z = 1
    while z not in table:
        table[z] = len(table)
        z = 2*z % l
    assert z == 1 and N % len(table) == 0
    return table


PLACES = sorted((l for l in range(3, N+2, 2)
                 if l % 8 != 3 and N % (l-1) == 0 and primes(l) == (l,)),
                key=lambda l: (len(logs(l)), l))


@lru_cache(1024)
def images(pool, target, l, period):
    # All products with nonnegative exponents, separated by exponent vectors.
    # Includes nonunits when l itself belongs to the pool.
    modulus = 16*l
    group = {1}
    for p in pool:
        step = pow(p, period, modulus)
        for z in list(group):
            w = z*step % modulus
            while w not in group:
                group.add(w)
                w = w*step % modulus
    out = [0]*l
    for i, es in enumerate(product(range(period), repeat=len(pool))):
        base = prod(pow(p, a, modulus) for p, a in zip(pool, es)) % modulus
        for z in group:
            y = base*z % modulus
            if y % 16 == target:
                out[y % l] |= 1 << i
    return out


@lru_cache(20000)
def local(r, e, direction, l, d, period):
    # d stands for the reduced exponent D modulo l-1.
    h = (d + direction*r) % (l-1)
    pool = primes(4**r - (-1)**d * (-e))
    target = (1 + 4*e*(-1)**h) % 16
    permitted = images(pool, target, l, period)
    lookup = logs(l)
    out = [0]*len(lookup)
    for x in range(1, l):
        T = 4*pow(x, d, l) % l
        A = 4*pow(x, h, l) % l
        V, M = T+e, 2*T+e
        L, C = (1+A*M) % l, (1+2*A*V) % l
        if not permitted[L] or (not L and V % l) or (not C and M % l):
            continue
        q = pow(x, r, l)
        rhs = 1+q*M*V if direction == 1 else q+M*V
        j = lookup.get(rhs % l)
        if j is not None:
            out[j] |= permitted[L]
    return out


def sieve(r, e, direction):
    # First allow unrelated exponents across places. Store t by a bit set.
    rows = {d: EVEN for d in range(N) if gcd(gcd(r, N), d) == 1}
    for l in PLACES:
        n = len(logs(l))
        rep = ((1 << N)-1)//((1 << n)-1)
        masks = {}
        for j in {d % (l-1) for d in rows}:
            arr = local(r, e, direction, l, j, 1)
            masks[j] = sum(1 << i for i, z in enumerate(arr) if z)*rep
        rows = {d: v & masks[d % (l-1)] for d, v in rows.items()
                if v & masks[d % (l-1)]}
        if not rows:
            return [0]
    # Enforce the same exponent vector modulo each listed period at every place.
    pairs = []
    for d, v in rows.items():
        while v:
            pairs.append((d, (v & -v).bit_length()-1))
            v &= v-1
    counts = [len(pairs)]
    for period in (2, 3, 4):
        active = [(d, t, -1) for d, t in pairs]
        for l in PLACES:
            n = len(logs(l))
            new = []
            for d, t, mask in active:
                mask &= local(r, e, direction, l, d % (l-1), period)[t % n]
                if mask:
                    new.append((d, t, mask))
            active = new
            if not active:
                break
        pairs = [(d, t) for d, t, mask in active]
        counts.append(len(pairs))
        if not pairs:
            break
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('Places', PLACES)
    print('r e sign(h-d) counts after periods 1,2,3,4 (stop at zero)')
    for r in range(1, 20, 2):
        for e, direction in product((-1, 1), repeat=2):
            c = sieve(r, e, direction)
            print(r, e, direction, c, flush=True)
            assert c[-1] == 0
