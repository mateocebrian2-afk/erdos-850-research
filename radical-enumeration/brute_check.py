"""Brute-force regression test for radical_enum.c.

Computes rad(m) for every m <= X+2 with a sieve (NumPy), then
  * counts the m with rad(m)^3 < 2*C*m (the program's candidate set), and
  * lists every n <= X with R(n) = rad(n(n+1)(n+2)) < C*n,
directly from the definition, with exact integers.

    python3 brute_check.py X C
"""
import sys
import numpy as np


def radicals(limit):
    rad = np.ones(limit + 1, dtype=np.int64)
    is_comp = np.zeros(limit + 1, dtype=bool)
    for p in range(2, limit + 1):
        if not is_comp[p]:
            rad[p::p] *= p
            is_comp[p * p::p] = True
    return rad


def main():
    X, C = int(sys.argv[1]), int(sys.argv[2])
    rad = radicals(X + 2)
    r = rad.astype(object)
    cand = sum(1 for k in range(1, X + 3) if r[k] ** 3 < 2 * C * k)
    hits = []
    for n in range(1, X + 1):
        g = 2 if n % 2 == 0 else 1
        R = int(rad[n]) * int(rad[n + 1]) * int(rad[n + 2]) // g
        if R < C * n:
            hits.append((n, R))
    print(f"X={X} C={C} candidates m={cand} hits={len(hits)}")
    for n, R in hits:
        print(f"hit n={n} R={R}")


if __name__ == "__main__":
    main()
