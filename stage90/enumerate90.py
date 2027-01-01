"""Reproduce the exact list in Pairs90.lean by integer comparisons."""

import csv
import sys


def admissible(b, u):
    return b * u < 6508 or (b <= 132 and u <= 75)


def main():
    rows = [(b, u) for u in range(9, 1085, 6)
            for b in range(6, 499, 6) if admissible(b, u)]
    if len(set(rows)) != 844 or len(rows) != 844:
        raise ValueError("Unexpected projection size")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["b", "u"])
    writer.writerows(rows)


if __name__ == "__main__":
    main()
