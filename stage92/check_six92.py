#!/usr/bin/env python3
"""Independent exact check of the total excess six in Six92.lean."""
from math import prod
from check_solo92 import C, smooth


def support(n):
    ps = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        ps.append(n)
    return ps


def check():
    lo, hi = 2**27 - 1, C*6**3
    bottom, top = 2**54 - 1, hi**2
    a, b = 2**21, 3**21
    count, pairs = 0, 0
    for gap in range(-2, 3):
        # T = y+j is a multiple of b and congruent to j-i modulo a.
        first = b*((gap * pow(b, -1, a)) % a)
        heights = tested = 0
        for t in range(first, top+1, a*b):
            if t < bottom:
                continue
            heights += 1
            if (t-gap) % a or t % b:
                raise ArithmeticError("CRT error")
            ps = support(t)
            r = prod(ps)
            for m in smooth(ps[::-1], hi//r):
                xj = r*m
                if xj < lo:
                    continue
                tested += 1
                for d in (-1, 1):
                    if (6*(xj+d)**5) % (t+d) == 0:
                        raise ArithmeticError(f"Possible neighbor at {t}, {xj}, {d}")
        count += heights
        pairs += tested
        print(f"j-i={gap:+d}  heights={heights}  pairs={tested}")
    if count != 606:
        raise ArithmeticError(f"Unexpected number of heights {count}")
    print(f"PASS  heights={count}  pairs={pairs}  neighbor tests={pairs*2}  survivors=0")


if __name__ == "__main__":
    check()
