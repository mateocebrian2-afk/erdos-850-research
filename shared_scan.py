"""Compare successive tests using only the endpoint pool and mandatory primes."""
from collections import Counter
from itertools import combinations
from math import prod

from shared_residues import passes

from cubic_ratio import primes
from shared_endpoints import states, compatible


def parity(z, P):
    mask = 0
    for j, p in enumerate(P):
        while z % p == 0:
            z //= p
            mask ^= 1 << j
    assert z == 1
    return mask


def classify(t):
    P = tuple(sorted(set(primes(t-1)) | set(primes(t+1))))
    B = tuple(primes(t))
    choices = list(states(P, B))
    l, r = parity(t-1, P), parity(t+1, P)
    a = sum(1 << j for j,p in enumerate(P) if (t-1) % p == 0)
    b = sum(1 << j for j,p in enumerate(P) if (t+1) % p == 0)
    assert any((s.left,s.right) == (l,r) and not a & ~s.allow_left
               and not b & ~s.allow_right for s in choices), t
    products = len({s.product for s in choices})
    if products == 1:
        return "singleton", products
    status = "union excludes"
    for s, w in combinations(choices, 2):
        if compatible(s, w):
            assert compatible(s, w, ordered=False)
            if passes(P, prod(B), s, w):
                return "survives", products
            status = "residues only"
        elif status != "residues only" and compatible(s, w, ordered=False):
            status = "ordered only"
    return status, products


def scan(start, count):
    counts, records = Counter(), {}
    for x in range(start, start + count):
        status, products = classify(x+1)
        counts[status] += 1
        if status not in records or products > records[status][0]:
            records[status] = products, x
    print("Starts", start, "through", start+count-1)
    for status in ("singleton", "union excludes", "ordered only", "residues only", "survives"):
        print(status, counts[status], "max (classes, first x)", records.get(status))
    print("Cumulative exclusions:", counts["singleton"],
          counts["singleton"] + counts["union excludes"],
          count - counts["survives"] - counts["residues only"], count - counts["survives"])


if __name__ == "__main__":
    assert __debug__
    scan(1, 100000)
    scan(16000001, 10000)
