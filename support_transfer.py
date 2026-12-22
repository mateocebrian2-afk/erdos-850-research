"""A common external modulus and support transfer for 16 anchors.

Python 3.8+ with assertions. The projection method adapts the seed in
one_internal.py (see SUPPORT_TRANSFER.md for the pinned source).
"""
from functools import lru_cache
from itertools import product
from math import gcd, prod

ANCHORS = (
    20002925, 20012283, 20018408, 20020608, 20045767, 20047111,
    20049134, 20061848, 20067607, 20070968, 20076248, 20083928,
    20084406, 20095831, 20097027, 21821191,
)
R = (2, 3, 5, 7, 11, 13)
M = 2 * prod(R)


def factors(n):
    assert n >= 1
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def allowed_primes():
    for q in list(range(5, 332)) + [521]:
        if (factors(q) == {q: 1} and
                all((x+i) % q for x in ANCHORS for i in range(3)) and
                any((q-1) % (2*r) == 0 for r in R)):
            yield q


@lru_cache(None)
def bins(q, r, bases):
    # Bit j encodes the jth tuple from product(range(r), repeat=len(bases)).
    out = {}
    powers = [[pow(p, k*((q-1)//r), q) for k in range(r)] for p in bases]
    for j, terms in enumerate(product(*powers)):
        z = prod(terms) % q
        out[z] = out.get(z, 0) | (1 << j)
    return out


def project(S, F, qs):
    possible = {(r, i): (1 << r**len(s)) - 1
                for r in R for i, s in enumerate(S)}
    tests = []
    for q in qs:
        keys = [(r, i) for r in R if (q-1) % (2*r) == 0 for i in range(3)]
        assert keys
        rows = []
        inverses = [pow(f, -1, q) for f in F]
        for a in range(1, q-2):
            ratios = [(a+i)*inv % q for i, inv in enumerate(inverses)]
            if any(pow(v, (q-1)//2, q) != 1 for v in ratios):
                continue
            row = []
            for r, i in keys:
                z = pow(ratios[i], (q-1)//(2*r), q)
                mask = bins(q, r, S[i]).get(z, 0) & possible[r, i]
                if not mask:
                    break
                row.append(mask)
            else:
                rows.append(row)
        if not rows:
            return None
        tests.append((keys, rows))
        while True:
            prev = possible.copy()
            for ks, rs in tests:
                unions = [0]*len(ks)
                for row in rs:
                    if all(possible[k] & z for k, z in zip(ks, row)):
                        for j, z in enumerate(row):
                            unions[j] |= z
                if not unions[0]:
                    return None
                for k, z in zip(ks, unions):
                    possible[k] &= z
            if prev == possible:
                break
    return possible


def check_projection(S, qs, x):
    # Only a source of examples. Exhaustiveness comes from project().
    known = {}
    for u in list(range(1, 49)) + [x]:
        V = [factors(u+i) for i in range(3)]
        if not all(set(v) <= set(s) for s, v in zip(S, V)):
            continue
        F = tuple(prod(p for p, e in v.items() if e % 2) for v in V)
        assert F not in known
        known[F] = (u, V)

    masks = [[prod(p**e for p, e in zip(s, es))
              for es in product(range(2), repeat=len(s))] for s in S]
    seen = set()
    for F in product(*masks):
        Z = project(S, F, qs)
        if Z is None:
            continue
        u, V = known[F]
        for r in R:
            for i, s in enumerate(S):
                index = 0
                for p in s:
                    index = index*r + (V[i].get(p, 0)//2) % r
                assert Z[r, i] == 1 << index
        seen.add(u)
    bins.cache_clear()
    assert seen == {u for u, _ in known.values()} and x in seen
    return prod(map(len, masks)), sorted(seen - {x})


def marker(S, a, u):
    # (p,k,i) means p | y+k and we compare y+i to u+i.
    for p, k in sorted((p, k) for k, s in enumerate(S) for p in s):
        if p == 2:
            continue
        m = (p-1)//gcd(p-1, M)
        for i in range(3):
            if i not in (a, k) and pow(u+i, m, p) != pow(i-k, m, p):
                assert (u+i) % p and (i-k) % p
                return p, k, i
    raise AssertionError((S, a, u))


def main():
    qs = list(allowed_primes())
    assert len(qs) == 48 and M == 60060
    print("q", *qs)
    print("Q", prod(qs))
    total = classes = checks = 0
    for x in ANCHORS:
        S = [tuple(factors(x+i)) for i in range(3)]
        count, small = check_projection(S, qs, x)
        total += count
        classes += 1 + len(small)
        print(x, "patterns", count, "starts", *small, x)
        for a in range(3):
            marks = [marker(S, a, u) for u in small]
            print("  a", a, "markers", *marks)
            checks += len(marks)
    assert (total, classes, checks) == (3840, 44, 84)
    print("patterns", total, "classes", classes, "marker checks", checks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
