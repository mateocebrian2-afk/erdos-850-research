"""Exact margins and small-field tests for the four-ratio argument.

Run with Python 3.9+ and assertions enabled. No third-party packages.
The matrix routines take exponent pairs, with the fixed primes removed.
"""
from itertools import combinations, product
from math import gcd


def margins():
    K, L = 80, 720
    table = [
        (458556, 16033940, 33278388, 68096097, 97649092),
        (455672, 15845417, 32865976, 67273070, 72542634),
        (452788, 15658849, 32456088, 66459715, 47783802),
        (449904, 15474248, 32048642, 65656083, 23365078),
    ]
    print("d B A U V* 100*margin")
    for d, expected in enumerate(table, 1):
        B = A = 0
        blocks = [0, 0]
        for b, f, j in product(range(2), repeat=3):
            for a in range(K + 1):
                if a + b + f + j * d > K:
                    continue
                B += L + 1
                blocks[j] += L + 1
                A += sum(a for e in range(L + 1) if e + a + a//2 <= L)
        assert B == (8*K - 4*d)*(L + 1)
        U = V = 0
        conditions = 0
        for nu in range(2*K):
            conditions += 2*(2*L + K + nu + 1)
            r = nu + 1
            assert conditions == 2*r*(2*L + K + 1) + r*(r - 1)
            U += max(0, B - conditions)
        for j, q in enumerate([K, K-d]):
            assert blocks[j] == 4*q*(L + 1)
            conditions = 0
            for nu in range(4*q):
                conditions += L + 1 + nu//2
                assert conditions == (nu+1)*(L+1) + nu**2//4
                V += max(0, blocks[j] - conditions)
        assert V >= 4*A
        margin = 50*A + 99*U - (100*K + L)*B
        assert margin > 100*K + L
        assert (B, A, U, V, margin) == expected
        print(d, B, A, U, V, margin)

    weights = [12 + 50*a + 100*b for e, a, b in
               product(range(13), range(7), range(2)) if a + 2*b <= 6]
    gain = sum(len(weights) - sum(14+t for t in range(r)) for r in range(1, 9))
    margin = 46*gain - sum(weights)
    assert (len(weights), max(weights), sum(weights), gain, margin) == (
        156, 312, 28522, 660, 1838)
    assert margin > max(weights)
    print("neighbors B 100*height 100*cost order 100*margin")
    print(len(weights), max(weights), sum(weights), gain, margin)


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**j * v * determinant([r[:j]+r[j+1:] for r in rows[1:]])
               for j, v in enumerate(rows[0]) if v)


def minor_gcd(rows, size):
    """Zero for a deficient matrix. Each row has length size."""
    value = 0
    for selection in combinations(rows, size):
        value = gcd(value, determinant(selection))
        if value == 1:
            break
    return value


def ratio_rows(A, B, C):
    """For disjoint prime supports outside S. Columns Xi/n, Yi/m, Xj/n, Yj/m."""
    return ([(r, w, 0, 0) for r, w in A] +
            [(0, 0, r, w) for r, w in B] +
            [(-r, -w, -r, -w) for r, w in C])


def full_rank_mod(rows, p):
    """Independent finite-field elimination."""
    basis = {}
    for row in rows:
        u = [a % p for a in row]
        for i in range(len(u)):
            if not u[i]:
                continue
            if i not in basis:
                inv = pow(u[i], -1, p)
                basis[i] = [(a * inv) % p for a in u]
                break
            u = [(a - u[i]*b) % p for a, b in zip(u, basis[i])]
    return len(basis) == 4


def block_test():
    for p in (2, 3, 5, 7, 11):
        # Representatives of every row subspace of F_p^2.
        reps = [[], [(0, 1)], [(1, 0), (0, 1)]] + [[(1, a)] for a in range(p)]
        vectors = list(product(range(p), repeat=2))
        kernels = [[v for v in vectors if all((r*v[0]+w*v[1]) % p == 0
                                             for r, w in block)]
                   for block in reps]
        count = passed = 0
        for triple in product(range(len(reps)), repeat=3):
            A, B, C = [reps[t] for t in triple]
            X, Y, Z = [kernels[t] for t in triple]
            target = set(Z)
            injective = not any((u != (0, 0) or v != (0, 0)) and
                               ((-u[0]-v[0]) % p, (-u[1]-v[1]) % p) in target
                               for u, v in product(X, Y))
            rows = ratio_rows(A, B, C)
            assert full_rank_mod(rows, p) == injective
            assert (minor_gcd(rows, 4) % p != 0) == injective
            count += 1
            passed += int(injective)
        print(f"F_{p} block triples {count} injective {passed}")

    # Synthetic multiplicities, not a purported match.
    for a, b, r, s in product(range(1, 6), repeat=4):
        rows = [(a, b), (r, 2*r), (s, 2*s)]
        assert minor_gcd(rows, 2) == abs(2*a-b)*gcd(r, s)
    print("exact doubling formula checked on 625 blocks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    margins()
    block_test()
