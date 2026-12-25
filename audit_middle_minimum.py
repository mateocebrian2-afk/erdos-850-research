"""Audit short minima by the first-order expansion modulo D squared."""
from math import isqrt


def run(k):
    R = 1 << (6 + 4*k)
    rows = valid = modular = hits = 0
    # Enumerate unordered factor pairs of |uz|, then both orderings.
    for size in range(1, R//17 + 1):
        for f in range(1, isqrt(size)+1):
            if size % f:
                continue
            g = size//f
            for u, w in ([(f, g), (g, f)] if f != g else [(f, f)]):
                for D in range(17, R//size+1, 8):
                    rows += 4
                    top = 4*D*u**2-w**2
                    if top == 0:
                        continue
                    # Choose c and the sign of z. Only denominators of the
                    # same sign as the numerator can yield positive N.
                    for z in (w, -w):
                        for den in (D*u*z+R//2, D*u*z-R//2):
                            if top*den <= 0 or top % den:
                                continue
                            N = top//den
                            if not N & 1:
                                continue
                            valid += 1
                            for j, signed_z in ((k, -z), (k+1, z)):
                                ss = j*(j+1)*(2*j+1)//6
                                residue = 16*u + (4*(k+1)*N-D*N**3*ss)*signed_z
                                if residue % (D**2) == 0:
                                    modular += 1
                                    if j == k and z % 4:
                                        # Reflection gives z = -4 times 4^k L_k.
                                        continue
                                    hits += 1
                                    print("survivor", k, D, u, z, N, j)
    print(k, rows, valid, modular, hits)
    if hits:
        raise ArithmeticError("modular survivor")


if __name__ == "__main__":
    print("k rows odd_positive_N congruence_survivors after_reflection_check")
    for k in range(4):
        run(k)
