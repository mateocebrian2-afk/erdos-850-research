#!/usr/bin/env python3
"""Independent integer checks for the normalized difference. No Lean inputs."""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import gcd, prod, isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


def factors(n):
    assert n > 0
    f = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            f[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] += 1
    return f


@lru_cache(None)
def squares(p):
    return {i*i % p for i in range(1, p)}


def passes(u, v, p, e):
    assert e > 0 and not e % 2 and u % p
    # Multiply the congruence by u. The new square is (u*z)^2.
    t = u*((u-v)//p**e) % p
    return t in squares(p)


def ratios(h):
    total = even = local = 0
    for d in range(1, h):
        good = [(p, e) for p, e in factors(d).items() if e % 2 == 0]
        for j in range(1, h-d+1):
            if gcd(j, d) != 1:
                continue
            # (j+d)/j always qualifies. j/(j+d) qualifies iff d <= 30*j.
            orientations = 1 + (d <= 30*j)
            total += orientations
            if not good:
                continue
            even += orientations
            local += any(passes(j+d, j, p, e) for p, e in good)
            if orientations == 2:
                local += any(passes(j, j+d, p, e) for p, e in good)
    print(f"H={h}: eligible={total}, even={even}, local={local}, excluded={total-local}")
    if h <= 128:
        # A second count uses direct division and a search for the actual residue.
        counts = [0]*3
        for u in range(1, h+1):
            for v in range(1, min(h, 31*u)+1):
                if u == v or gcd(u, v) != 1:
                    continue
                counts[0] += 1
                opts = []
                for p, e in factors(abs(u-v)).items():
                    if not e % 2:
                        opts.append(any((u*z*z-(u-v)//p**e) % p == 0 for z in range(1,p)))
                counts[1] += bool(opts)
                counts[2] += any(opts)
        assert counts == [total, even, local]
    extra, more = slow_ratios(h)
    assert total+extra == 2*sum(
        n*prod(p-1 for p in factors(n))//prod(factors(n)) for n in range(2, h+1))
    print(f"H={h}, all: eligible={total+extra}, survivors={local+more}, "
          f"excluded={total+extra-local-more}")


def slow_ratios(h):
    # v > 31*u. Enumerate the finite alternative even if the local one
    # succeeds, so the two counts are independent.
    total = local = tried = integral = pairs = matches = 0
    for u in range(1, (h-1)//31 + 1):
        for v in range(31*u+1, h+1):
            if gcd(u, v) != 1:
                continue
            total += 1
            local += any(passes(u, v, p, e) for p,e in factors(v-u).items() if e%2 == 0)
            for k in range(31, (v-1)//u+1):
                tried += 1
                X2, rest = divmod(k*(v-u), v-u*k)
                if rest:
                    continue
                X = isqrt(X2)
                if X*X != X2 or X < 2:
                    continue
                integral += 1
                Y, rest = divmod(X**3, k)
                if rest or Y <= X:
                    continue
                pairs += 1
                assert v*(Y-X) == u*(X**3-X)
                matches += all(factors(X+i).keys() == factors(Y+i).keys() for i in (-1,0,1))
    print(f"H={h}, v>31u: eligible={total}, local={local}, trials={tried}, "
          f"square={integral}, pairs={pairs}, matches={matches}")
    assert matches == 0
    return total, local


def centers():
    # Keep only equal central supports. Neither endpoint has been assumed.
    groups = defaultdict(list)
    for n in range(2, 20001):
        groups[tuple(factors(n))].append(n)
    pairs = rises = mixed = rare = 0
    for numbers in groups.values():
        for i, X in enumerate(numbers):
            if X > 512:
                break
            for Y in numbers[i+1:]:
                if Y == X**3:
                    continue
                P = X**3-X
                g = gcd(Y-X, P)
                u, v = (Y-X)//g, P//g
                Z = u*(X*X-1)+v
                assert X*Z == v*Y
                f = factors(Z)
                c = prod(p**(e % 3) for p, e in f.items())
                r = prod(p**(e // 3) for p, e in f.items())
                assert u*X**2+v == c*r**3+u and v*(u-v)**2 % c == 0
                pairs += 1
                mixed += Y % X != 0
                fx, fy = factors(X), factors(Y)
                for p, a in fx.items():
                    if fy[p] > 3*a:
                        rises += 1
                        assert factors(abs(u-v))[p] == 2*a
                        assert passes(u, v, p, 2*a)
                        assert (u*(X//p**a)**2-(u-v)//p**(2*a)) % p == 0
                if X**3 % Y == 0 and v <= 31*u:
                    rare += 1
                    k = X**3//Y
                    assert k < 31
                    assert any((k-1) % p for p in factors((X-1)*(X+1))) or X < 7 or (
                        len(factors(X-1)) < 2 or len(factors(X+1)) < 2)
    print(f"Central pairs={pairs}, X does not divide Y={mixed}, cubic rises={rises}, small k={rare}")


def density(cut=10000):
    # Finite Euler product and rigorous tail enclosure by integral comparison.
    partial = Fraction(8, 9)
    for p in range(3, cut+1, 2):
        if factors(p) == {p: 1}:
            partial *= 1 - Fraction(1, 2*(p+1)**2)
    lo = partial*(1 - Fraction(1, 2*(cut+1)))
    scale = 10**6
    print(f"Density of local failures, units 1/{scale}: "
          f"{int(lo*scale)} to {int(partial*scale)+1}")
    assert lo > Fraction(83, 100)


if __name__ == "__main__":
    density()
    centers()
    for height in (128, 1024, 4096):
        ratios(height)
