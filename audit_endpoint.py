"""Audit ENDPOINT_GAP.md with integer intervals and the opposite numerator."""
from bisect import bisect_left, bisect_right
from math import isqrt


def root(n, k):
    if k == 4:
        return isqrt(isqrt(n))
    low, high = 1, 1 << ((n.bit_length() + k - 1) // k)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**k <= n:
            low = mid
        else:
            high = mid
    assert low**k <= n < (low + 1)**k
    return low


def first(p, limit):
    # Enumerate (v,d) rather than a. Allow composite bases.
    Q = p
    v = 1
    while Q**4 < limit:
        R = Q**4
        for d in range(4*v//15 + 1):
            if R >= limit:
                break
            if p == 2 or d or Q <= 5:
                yield R, Q
            R *= p
        Q *= p
        v += 1


def options(R, Q, limit, table):
    margin = 4*R//Q if Q >= 4 else 2*R
    lo, hi = max(16, R-margin), min(R+margin, limit-1)
    # Test the entire interval, even when the fourth root does not divide X_i.
    for t in range(root(lo-1,4)+1,root(hi,4)+1):
        yield t**4
    if table is not None:
        yield from table[bisect_left(table,lo):bisect_right(table,hi)]
    else:
        for b in range(17,hi.bit_length()):
            t = root(hi,b)
            while t >= 2 and t**b >= lo:
                yield t**b
                t -= 1


def verify(bases, limit, table):
    rows = tests = exact = 0
    for p in bases:
        for R,Q in first(p,limit):
            rows += 1
            for U in options(R,Q,limit,table):
                if U == R:
                    continue
                tests += 1
                if 2*(U-1) % abs(U-R) == 0:
                    print('unresolved', R, Q, U)
                    exact += 1
    print('rows',rows,'candidate tests',tests,'exact divisions',exact)
    if exact:
        raise ArithmeticError('unresolved pair')


if __name__ == '__main__':
    print('base 2')
    verify([2], 1 << 642, None)
    # The odd pair needs only powers t^b < 2^322 with b >= 17.
    limit = 1 << 322
    max_base = root(limit-1,17)
    powers = []
    for t in range(2,max_base+1):
        z = t**17
        while z < limit:
            powers.append(z)
            z *= t
    powers.sort()
    print('odd pair, maximum base',max_base,'table entries',len(powers))
    verify(range(3,max_base+1,2), limit, powers)
