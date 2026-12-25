"""Reconstruct the initial M from every possible short minimum. Python 3."""
from fractions import Fraction


def run(k):
    bound = 64 * 16**k
    rows = valid = integral = hits = 0
    for D in range(17, bound + 1, 8):
        for u in range(1, bound // D + 1):
            for size in range(1, bound // (D*u) + 1):
                for z in (-size, size):
                    for c in (-1, 1):
                        rows += 1
                        N, rem = divmod(4*D*u*u - z*z, D*u*z - c*(bound//2))
                        if rem or N <= 0 or N % 2 == 0:
                            continue
                        valid += 1
                        T = Fraction(u, 4**k)
                        Z = Fraction(z, 4**(k+1))
                        step = Fraction(D*N, 4)
                        for candidate in (-Z, Z + step*T):
                            L, t = candidate, T
                            for _ in range(k):
                                t += N*L
                                L += step*t
                            M = abs(t + N*L) / 4
                            if not M or M.denominator != 1:
                                continue
                            integral += 1
                            if M.numerator % (D*D) == 0:
                                print("survivor", k, D, u, z, c, N, M)
                                hits += 1
    print(k, rows, valid, integral, hits)
    if hits:
        raise ArithmeticError("short minimum survived")


if __name__ == "__main__":
    print("k rows odd_positive_N positive_integral_M divisible_by_D_squared")
    for k in range(4):
        run(k)
