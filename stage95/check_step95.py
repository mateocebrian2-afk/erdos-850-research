"""Reproduce the finite radical progression check by an independent prime sieve."""
from array import array
from math import lcm

C = 7_573_500


def main():
    rad = array("I", [1])*(C+2)
    for p in range(2, C+2):
        if rad[p] == 1:
            for n in range(p, C+2, p):
                rad[n] *= p
    active = candidates = first = second = 0
    for x in range(1, C):
        m = lcm(rad[x], rad[x+1], rad[x+2])
        limit = C*(x+1) if x >= 64 else min(x**5, C*(x+1))
        if m > limit:
            continue
        active += 1
        candidates += limit // m
        a, b, c = x**5, (x+1)**5, (x+2)**5
        for d in range(m, limit+1, m):
            y = x + d
            if a % y:
                continue
            first += 1
            if b % (y+1):
                continue
            second += 1
            if c % (y+2) == 0:
                raise ArithmeticError(f"survivor {x=}, {y=}")
    print(f"Lower entries {C-1}, nonempty progressions {active}, candidates {candidates}")
    print(f"After position zero {first}, after one {second}, after two 0. PASS.")


if __name__ == "__main__":
    main()
