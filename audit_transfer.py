"""Recheck the transfer log via direct residue sets. No project imports."""
from ast import literal_eval
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path


def factor(n):
    f = {}
    for p in range(2, isqrt(n)+1):
        while n % p == 0:
            f[p] = f.get(p, 0)+1
            n //= p
    if n > 1:
        f[n] = 1
    return f


@lru_cache(None)
def images(q, s, r):
    # Map each residue vector of half-exponents to a multiplicative character.
    return {e: pow(prod(b**k for b, k in zip(s, e)), (q-1)//r, q)
            for e in product(range(r), repeat=len(s))}


@lru_cache(None)
def squares(q):
    return {z*z % q for z in range(1, q)}


def verify(S, parity, qs, primes, expect):
    F = [prod(p**e for p, e in zip(s, b)) for s, b in zip(S, parity)]
    sets = {}
    tests = []
    for q in qs:
        allowed = [(a, a+1, a+2) for a in range(1, q-2)
                   if all((a+i)*f % q in squares(q) for i, f in enumerate(F))]
        if not allowed:
            return False
        for r in primes:
            if (q-1) % (2*r):
                continue
            for i, s in enumerate(S):
                if (r, i) not in sets:
                    sets[r, i] = set(images(q, s, r))
        tests.append((q, allowed))
        while True:
            changed = False
            for j in range(len(tests)-1, -1, -1):
                l, rows = tests[j]
                for r in reversed(primes):
                    if (l-1) % (2*r):
                        continue
                    for i, s in enumerate(S):
                        vals = images(l, s, r)
                        prefix = pow(F[i], (l-1)//(2*r), l)
                        options = {prefix*vals[e] % l for e in sets[r, i]}
                        keep = [row for row in rows
                                if pow(row[i], (l-1)//(2*r), l) in options]
                        if not keep:
                            return False
                        if len(keep) < len(rows):
                            changed = True
                            rows = keep
                        hit = {pow(row[i], (l-1)//(2*r), l) for row in rows}
                        prev = sets[r, i]
                        if len(hit) != len(options):
                            sets[r, i] = {e for e in prev if prefix*vals[e] % l in hit}
                            changed = True
                tests[j] = l, rows
            if not changed:
                break
    assert expect
    for r in primes:
        for i, s in enumerate(S):
            assert sets[r, i] == {tuple(expect[i].get(p, 0)//2 % r for p in s)}
    return True


def main():
    lines = Path(__file__).with_name("support_transfer.log").read_text().splitlines()
    qs = list(map(int, lines[0].split()[1:]))
    assert len(set(qs)) == len(qs) == 48
    assert all(factor(q) == {q: 1} for q in qs)
    Q = prod(qs)
    assert Q == int(lines[1].split()[1])
    primes = tuple(factor(60060))
    assert prod(primes)*2 == 60060
    total = classes = marks = 0
    anchors = set()
    for j in range(2, len(lines)-1, 4):
        x, _, count, _, *starts = lines[j].split()
        x = int(x)
        assert x not in anchors
        anchors.add(x)
        S = [tuple(factor(x+i)) for i in range(3)]
        assert all(gcd(x+i, Q) == 1 for i in range(3))
        starts = list(map(int, starts))
        assert x == starts[-1]
        targets = {}
        for u in starts:
            V = [factor(u+i) for i in range(3)]
            assert all(set(v) <= set(s) for s, v in zip(S, V))
            key = tuple(tuple(v.get(p, 0) % 2 for p in s) for s, v in zip(S, V))
            assert key not in targets
            targets[key] = V
        n = 0
        for b in product(*(product((1, 0), repeat=len(s)) for s in S)):
            assert verify(S, b, qs, primes, targets.get(b)) == (b in targets)
            n += 1
        assert n == int(count)
        total += n
        classes += len(targets)
        for a in range(3):
            prefix, data = lines[j+1+a].split('markers ')
            assert int(prefix.split()[1]) == a
            witnesses = literal_eval('['+data.replace(') (', '), (')+']')
            assert len(witnesses) == len(starts)-1
            for u, (p, k, i) in zip(starts[:-1], witnesses):
                assert p in S[k] and i in range(3) and i not in (a, k)
                v = (i-k)*pow(u+i, -1, p) % p
                assert v and pow(v, (p-1)//gcd(60060, p-1), p) != 1
                marks += 1
        images.cache_clear()
        print(x, n, len(targets), flush=True)
    assert (len(anchors), total, classes, marks) == (16, 3840, 44, 84)
    print("checked", len(anchors), total, classes, marks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
