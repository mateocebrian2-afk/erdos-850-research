"""Reproduce the candidate list independently of Lean, using integer arithmetic."""

import csv
import sys


def admissible(b, u):
    if b == 6:
        return b*u < 26460
    # Compute the least certified logarithmic threshold, then use 4.65 w.
    for n in range(47, 54):
        if 2100000000*u*(n+1)**6 * 100000**n < 271828**n:
            break
    else:
        n = 54
    return 100*b*u < 465*(n+4)**2


def main():
    rows = [(b, u) for u in range(9, 4410, 6)
            for b in range(6, 499, 6) if admissible(b, u)]
    if len(set(rows)) != 2213 or len(rows) != 2213:
        raise ValueError("Unexpected projection size")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["b", "u"])
    writer.writerows(rows)


if __name__ == "__main__":
    main()
