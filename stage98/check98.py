#!/usr/bin/env python3
"""Exercise the sparse rejection test on a nonvacuous two-position control."""
from collections import Counter
from heapq import heappop, heappush
from math import gcd, lcm
from pathlib import Path
import sys

from colors98 import test_colors
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "stage97"))
from check97 import radicals, factors, iterate


def fibre(F, b):
    """Enumerate by the prime powers of b, without looping over shifts."""
    g = gcd(b, F)
    B, L = b//g, F//g
    terms = [1] if B > 1 else []
    for p in factors(b):
        for a in terms.copy():
            a *= p
            while a < B:
                terms.append(a)
                a *= p
    return {(B-a)//L for a in terms if (B-a) % L == 0}


def separator(lists, Y):
    all_u = set.union(*lists)
    limit = 2*(Y.bit_length()*len(all_u)**2 + 1)
    for k in range(2, limit+1):
        if len(factors(k)) == 1 and len({u % k for u in all_u}) == len(all_u):
            return k
    raise AssertionError("no separating prime power within the proved bound")


def common_residues(lists, k):
    return set.intersection(*({u % k for u in row} for row in lists))


def build_table(F, k, H):
    """Visit a residue at most once, at its least supported positive value."""
    todo = [1]
    result = {}
    while todo:
        a = heappop(todo)
        z = a % (F*k)
        if z in result:
            continue
        result[z] = a
        for p in factors(F):
            if a*p < H:
                heappush(todo, a*p)
    return list(result.values())


def verify_table(y, width, F, k, entries):
    """Check only the two finite tests of Sparse98. Input need not be sorted."""
    M, H = F*k, y+width
    assert 1 in entries and all(0 < a < H for a in entries)
    best = {}
    for a in entries:
        best[a % M] = min(a, best.get(a % M, H))
    for a in entries:
        for p in factors(F):
            if a*p < H:
                assert best.get(a*p % M, H) <= a*p
    free = set()
    for c in range(1, k+1):
        t = y-F*c
        if t > 0 and all(best.get(z % M, H) <= z for z in range(t, t+width)):
            free.add(c % k)
    return free


def controls(limit=1_000_000):
    rad = radicals(limit+2)
    assert not any(lcm(rad[y], rad[y+1], rad[y+2]) < y for y in range(1, limit+1))
    print("Three positions through 10^6: 0 pass the initial radical bound.")
    print("Two-position control through 10^6")
    counts, matches = Counter(), []
    for y in range(2, limit+1):
        F = rad[y]*rad[y+1]
        if F >= y:
            continue
        counts["cases"] += 1
        direct = {(y-x)//F for x in range(y-F, 0, -F)
                  if rad[x] == rad[y] and rad[x+1] == rad[y+1]}
        matches.extend((y-u*F, y) for u in sorted(direct))
        chain = iterate(y, F, 2, [y-u*F for u in direct])
        rows = [fibre(F, y+i) for i in range(2)]
        exact = set.intersection(*rows)
        assert direct == exact
        k = separator(rows, y+1)
        assert common_residues(rows, k) == {u % k for u in exact}
        entries = build_table(F, 3, y+2)
        free = verify_table(y, 2, F, 3, entries)
        assert free == common_residues(rows, 3) == {u % 3 for u in direct}
        if not all(rows):
            counts["empty"] += 1
        if chain[-1] < y:
            counts["survivors"] += 1
            if not direct:
                counts["incompatible" if all(rows) else "missing"] += 1
        if y == 4374:
            assert F == 210 and rows == [{19}, {15, 20}]
            assert common_residues(rows, 2) == {1} and not free
            print(f"y={y} F={F} rows={list(map(sorted, rows))} mod 2: [1], mod 3: []")
            print(f"At k=3 the closed table has {len(entries)} entries out of {F*3} residues.")
            print(f"The first separating prime power is {k}.")
    assert counts == Counter(cases=135, empty=125, survivors=31, missing=21, incompatible=1)
    assert len(matches) == 9 and (75, 1215) in matches
    print(dict(counts))
    print("Positive controls:", matches)
    print("The certificates at k=3 reject exactly 126 of 135 starts.")
    print("The 22 false positives of the previous necessary test are all rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are enabled")
    controls()
    test_colors()
    print("PASS")
