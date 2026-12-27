"""Second, independent implementation of the search in radical_enum.c.

Shares no code with radical_enum.c.  It enumerates the same candidate set
{m <= X+2 : rad(m)^3 < 2 C m} in a different way, by building m prime by prime
with all exponents at once (depth-first over primes in increasing order),
and it factors the neighbours with sympy.primefactors.

    python3 indep_enum.py X C
prints the number of candidates, the number of starts tested and every
n <= X with R(n) = rad(n(n+1)(n+2)) < C n.
"""
import sys
from math import prod
from sympy import primefactors, primerange


def main():
    X, C = int(sys.argv[1]), int(sys.argv[2])
    lim = X + 2
    rmax = 1
    while (rmax + 1) ** 3 < 2 * C * lim:
        rmax += 1
    primes = list(primerange(2, rmax + 1))
    cands = []

    def dfs(i, m, r):
        # m has radical r and uses only primes below primes[i]
        if r ** 3 < 2 * C * m:
            cands.append((m, r))
        for j in range(i, len(primes)):
            p = primes[j]
            if r * p > rmax or m * p > lim:
                break
            mm = m * p
            while mm <= lim:
                dfs(j + 1, mm, r * p)
                mm *= p

    dfs(0, 1, 1)
    rad_cache = {}

    def rad(k):
        if k not in rad_cache:
            rad_cache[k] = prod(primefactors(k)) if k > 1 else 1
        return rad_cache[k]

    for m, r in cands:
        rad_cache[m] = r
    hits = {}
    tested = 0
    for m, r in cands:
        for n in (m - 2, m - 1, m):
            if n < 1 or n > X:
                continue
            tested += 1
            g = 2 if n % 2 == 0 else 1
            others = [k for k in (n, n + 1, n + 2) if k != m]
            t = r * rad(others[0])
            if t >= g * C * n:
                continue
            t *= rad(others[1])
            if t < g * C * n:
                hits[n] = t // g
        if len(rad_cache) > 4_000_000:
            rad_cache.clear()
            for mm, rr in cands:
                rad_cache[mm] = rr
    print(f"X={X} C={C} radical bound r<={rmax} candidates m={len(cands)} starts n tested={tested} hits={len(hits)}")
    for n in sorted(hits):
        print(f"hit n={n} R={hits[n]}")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
