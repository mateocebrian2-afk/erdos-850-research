"""Recompute the finite square-class filter and test the gap identities.

This Python file is independent of the Lean proof and supplies no inputs to it.
"""
from itertools import permutations, product, combinations
from math import gcd, prod


def masks(mod, prime):
    # List all triples of residues w_i for which some two residues x, y
    # satisfy the support test and (x+i)(y+i) = w_i * t_i^2 modulo mod.
    roots = {z*z % mod for z in range(mod)}
    values = {a: {w for w in range(mod) if any(w*s % mod == a for s in roots)}
              for a in range(mod)}
    ok = set()
    for x, y in product(range(mod), repeat=2):
        if any(((x+i) % prime == 0) != ((y+i) % prime == 0) for i in range(3)):
            continue
        residues = [values[(x+i)*(y+i) % mod] for i in range(3)]
        ok.update(product(*residues))
    return ok


def filter_classes():
    classes = [w for w in range(1, 211) if 210 % w == 0]
    rows = list(permutations(classes, 3))
    assert len(rows) == 3360
    print(f"{len(classes)} square classes, {len(rows)} ordered distinct triples")
    for mod, p, count in [(3, 3, 456), (5, 5, 60), (7, 7, 6), (16, 2, 0)]:
        allowed = masks(mod, p)
        rows = [r for r in rows if tuple(w % mod for w in r) in allowed]
        print(f"After modulus {mod}, {len(rows)} triples")
        if len(rows) <= 6:
            print(rows)
        assert len(rows) == count


def factors(n):
    p, fs = 2, set()
    while p*p <= n:
        if n % p == 0:
            fs.add(p)
        while n % p == 0:
            n //= p
        p += 1
    if n > 1:
        fs.add(n)
    return fs


def block(z):
    return z*(z+1)*(z+2)


def screen(y, m, U):
    return gcd(y+1, U+m)*gcd(y*(y+2), U-2*m)


def check_gap(limit):
    pairs = gaps = intersections = 0
    for y in range(3, limit+1):
        for x in range(y-2, 0, -2):
            pairs += 1
            g = [gcd(x+i, y+i) for i in range(3)]
            G, e = prod(g), gcd(2, x)
            D = prod((x+i)//g[i] for i in range(3))
            assert G == gcd(block(x), e*(y-x)) and G*D == block(x)
        # Compare screens for all small multipliers at a fixed y, without
        # requiring a match or even a positive lower triple.
        U = block(y)//prod(factors(block(y)))
        t = range(1, 1+min(20, U//2))
        screens = {m: screen(y, m, U) for m in t}
        for m, n in combinations(t, 2):
            assert gcd(screens[m], screens[n]) == gcd(screens[m], gcd(y, 2)*(n-m))
            intersections += 1
        gaps += len(screens)
    print(f"{pairs} equal-parity pairs through y = {limit} passed the gcd identity")
    print(f"{gaps} screens, {intersections} pairwise intersections passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks require Python assertions.")
    filter_classes()
    check_gap(1200)
    print("PASS")
