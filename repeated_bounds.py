"""Generate the test at 650. Requires short_bounds.py from PR 31."""
from math import gcd
from short_bounds import cap


def rows():
    W = 650
    for h in range(2, W, 4):
        for i in range(1, W//h+1, 2):
            T = h*i
            for j in range(1, W//T+1, 2):
                if gcd(i, j) > 1 or gcd(i*j, 65) > 1:
                    continue
                R = h*j
                for a in range(1, (T-1)//6+1, 2):
                    if gcd(a, T) > 1:
                        continue
                    b, rem = divmod(W-(T+a)*j, 3*i)
                    if rem or b <= 0 or gcd(b, R) > 1:
                        continue
                    if h*b % 13 and h*b % 25:
                        yield W, h, i, j, a, b, cap(T//2, a, R+b, R//2)


if __name__ == "__main__":
    for row in rows():
        print(*row)
