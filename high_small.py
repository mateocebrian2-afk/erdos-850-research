"""Small-Q control for HIGH_POWERS.md. Uses only integer arithmetic."""
from bisect import bisect_left, bisect_right
from math import gcd

LIMIT = 2**20
CEILING = 3*LIMIT**4*16


def ratios():
    # Allow every Q when the first ratio is a fourth power.
    for Q in range(2, LIMIT+1):
        yield Q, Q**4
    # Positive excess requires v >= 6. Composite bases are harmless.
    for p in range(2, 11):
        Q, v = p**6, 6
        while Q <= LIMIT:
            for d in range(1, v//6+1):
                yield Q, Q**4*p**d
            Q *= p
            v += 1


def same(x, y):
    g = gcd(x, y)
    return pow(g, x.bit_length(), x) == 0 and pow(g, y.bit_length(), y) == 0


def run():
    # U is a fourth power or has exponent at least 25.
    options = set()
    for b in [4] + list(range(25, CEILING.bit_length())):
        t = 2
        while (value := t**b) <= CEILING:
            options.add(value)
            t += 1
    powers = sorted(options)
    del options
    counts = [0]*5
    for Q, R in ratios():
        counts[0] += 1
        radius = 2*(R-1)//max(1, Q-2)
        for U in powers[bisect_left(powers, R-radius):bisect_right(powers, R+radius)]:
            if R == U:
                continue
            counts[1] += 1
            for i in range(3):
                for j in range(3):
                    if i == j:
                        continue
                    Xi, rem = divmod((j-i)*(R-1), U-R)
                    x = Xi-i
                    if rem or x < 1:
                        continue
                    counts[2] += 1
                    if (x+j) % Q:
                        continue
                    counts[3] += 1
                    y = R*(x+j)-j
                    if all(same(x+k, y+k) for k in range(3)):
                        counts[4] += 1
                        print("survivor", x, y, Q, R, U)
    print("first_ratios nearby_pairs positive_placements divisible_placements matches")
    print(*counts)
    if counts[-1]:
        raise ArithmeticError("small survivor")


if __name__ == "__main__":
    run()
