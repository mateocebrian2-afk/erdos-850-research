"""Brute-force cross-check of criterion_scan.c for x <= 3000 (evidence only).
Enumerates every squarefree divisor d>1 of x+i and tests (d/q)=1 at all odd
primes q of the other two terms, directly with Euler's criterion."""
import sys
from itertools import combinations
def primes(n):
    p, out = 2, []
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out
def leg(a, q):
    return 1 if pow(a % q, (q - 1) // 2, q) == 1 else -1
def fails(n, a, b):
    cols = primes(n)
    rows = [q for q in primes(a) + primes(b) if q != 2]
    for k in range(1, len(cols) + 1):
        for S in combinations(cols, k):
            d = 1
            for p in S: d *= p
            if all(leg(d, q) == 1 for q in rows): return True
    return False
X = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
two = 0; cnt = [0, 0, 0]
for x in range(1, X + 1):
    f = [fails(x, x+1, x+2), fails(x+1, x, x+2), fails(x+2, x, x+1)]
    for i in range(3): cnt[i] += f[i]
    two += sum(f) >= 2
print(X, *cnt, two)
