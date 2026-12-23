"""Recount split_density.py by recovering b from the target and a."""
from math import gcd
from itertools import combinations, product


def audit(limit=100000):
    ps = [[] for _ in range(limit+3)]
    classes = [1]*(limit+3)
    for p in range(2, len(ps)):
        if ps[p]:
            continue
        for n in range(p, len(ps), p):
            ps[n].append(p)
        power = p
        while power < len(ps):
            for n in range(power, len(ps), power):
                classes[n] = classes[n]//p if classes[n] % p == 0 else classes[n]*p
            power *= p

    def roots(n):
        d = [1]
        for p in ps[n]:
            d.extend([p*z for z in d])
        return d

    def good(a, p):
        return pow(a, p//2, p) == 1

    def kind(t, d, n):
        # 0 = ordinary, 1 or 2 = square or twice a square
        e = n//d
        return classes[e] if e < d and classes[e] <= t else 0

    def possible(i, j, k, d, c, x):
        n = x+i
        g = c
        target = classes[n]*d//gcd(classes[n], d)**2
        if g == 2:
            target = target//2 if target % 2 == 0 else 2*target
        # sf((v-1)(v+1)) determines b from a.
        divisors = roots(n)
        if 2 not in ps[n]:
            divisors += [2*z for z in divisors]
        for a in divisors:
            b = target*a//gcd(target, a)**2
            if gcd(a, b) > 2:
                continue
            if not all(good(-a, p) and good(b, p) for p in ps[x+j] if p > 2):
                continue
            if not all(good(-2*a, p) or good(2*b, p) for p in ps[n] if p > 2):
                continue
            # Reconstruct the two signs at k from v^2 and v^2-1.
            if all(good(c*(j-k), p) and good(c*(j-k-c)*a*b, p)
                   for p in ps[x+k] if p > 2):
                return True
        return False

    count = [0, 0, 0]
    for x in range(1, limit+1):
        choices = []
        for t in range(3):
            n = x+t
            tests = [p for u in range(x, x+3) if u != n for p in ps[u] if p > 2]
            choices.append([(t, d, kind(t, d, n)) for d in roots(n)
                            if d > 1 and all(good(d, p) for p in tests)])
        pairs = [pair for u, v in combinations(choices, 2) for pair in product(u, v)]
        if not pairs:
            continue
        count[0] += 1
        check = []
        for a, b in pairs:
            (i, d, z), (j, _, c) = sorted((a, b), key=lambda r: r[2])
            if z or not c or j-i != c:
                break
            check.append((i, j, 3-i-j, d, c, x))
        else:
            count[1] += 1
            if not any(possible(*args) for args in check):
                count[2] += 1
    print("basic, tested, removed", *count)
    if limit == 100000 and count != [28149, 12041, 6687]:
        raise ArithmeticError("split counts differ")


if __name__ == "__main__":
    audit()
