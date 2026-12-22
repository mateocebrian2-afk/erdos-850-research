"""Finite controls for RECIPROCITY.md. These checks are not the proof."""
from collections import Counter
from math import gcd


def val(n):
    return (n & -n).bit_length()-1


def odd(n):
    return n >> val(n)


def minus(h):
    return h % 4 == 3


def two(h):
    return h % 8 in (3, 5)


def compatible(x, y):
    # For every crossed pair infer each Jacobi symbol from the index
    # difference and the two valuations, then apply reciprocity.
    for X, Y in ((x, y), (y, x)):
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                u, w = X+i, Y+j
                h, l = odd(u), odd(w)
                bit = ((i < j)*minus(l) + (j < i)*minus(h)
                       + (val(u)+val(i-j))*two(l)
                       + (val(w)+val(i-j))*two(h)
                       + minus(h)*minus(l))
                if bit % 2:
                    return False
    return True


def check(x, y):
    D = y-x
    assert val(D) != 2
    P = x*(x+1)*(x+2)
    g = gcd(D, P)
    a, b = D//g, P//g
    growth = any(val(x+i) < val(y+i) for i in (0, 2))
    if D % 8:
        u, v = (x, y) if x % 8 == 0 else (y, x)
        assert u % 8 == 0 and v % 8 == 6
        assert odd(u) % 4 == 3 and odd(v+2) % 4 == 1
        assert val(b) == max(val(x), val(x+2)) >= 3
        assert a % 4 == odd(b) % 4
    elif x % 8 in (2, 4):
        assert D % 16 == 0
    if growth and b % 4 == 0:
        assert D % 8 and b % 8 == 0 and a % 4 == odd(b) % 4


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    for x in range(1, 1025):
        for y in range(x+2, 1025, 2):
            if compatible(x, y):
                check(x, y)
                counts[x % 8, y % 8] += 1
    assert set(counts) == {(i, i) for i in range(8)} | {(0, 6), (6, 0)}
    print('Crossed-symbol controls through 1024, x < y, same parity')
    print('Necessary signs only, not actual matches')
    print(sorted(counts.items()))
    print('All checks passed.')
