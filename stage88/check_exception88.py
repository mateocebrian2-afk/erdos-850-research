"""Reproduce the fixed-base search by modular exponentiation in Python.

No input files are needed. Neither the list of primes nor the input tuples
are imported from Lean. Run with Python 3.9 or later.
"""

from itertools import product
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def lifts(old, step, period):
    a0, b0, c0, d0, t0, u0 = old

    def choose(x):
        return range(x, period, step)

    for b, u in product(choose(b0), choose(u0)):
        if b % 6 or u % 6 != 3 or (b or period) * u >= 1890:
            continue
        for a in choose(a0):
            if gcd(a, 6) != 1:
                continue
            for t in choose(t0):
                if t % 3 == 0 or (t-u) % gcd(period, 8):
                    continue
                for d in choose(d0):
                    if d % 2:
                        for c in choose(c0):
                            yield (a, b, c, d, t, u)


def test(row, p, period, field):
    a, b, c, d, t, u = row
    y = (pow(2, a, field) * pow(p, b or period, field) + 1) % field
    z = (pow(2, c, field) * pow(p, d, field) + 1) % field
    return (pow(3, t, field) * pow(y, u, field) - pow(3, u, field) * z) % field == 0


def main():
    chars = [p for p in range(5, 500001) if 5322240 % (p-1) == 0 and prime(p)]
    assert len(chars) == 107
    step = 1
    rows = [(p, (0,)*6) for p in chars]
    print("period,rows,bases")
    for period in (12, 36, 72, 360):
        fields = [l for l in range(5, period+2)
                  if prime(l) and period % (l-1) == 0 and step % (l-1)]
        rows = [(p, row) for p, old in rows for row in lifts(old, step, period)
                if all(test(row, p, period, l) for l in fields)]
        step = period
        print(period, len(rows), len({p for p, _ in rows}), sep=",")
    assert not rows


if __name__ == "__main__":
    main()
