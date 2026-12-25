"""Audit SIGNED_GAP.md with integer intervals and the opposite numerator."""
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
    # Enumerate (v,d) rather than a. Either side can have the higher
    # normalized exponent in the base-2 check.
    v = 1 if p == 2 else 7
    Q = p**v
    while Q**4 < limit:
        start = 0 if p == 2 else 4*v//15+1
        for d in range(start,4*v//13+1):
            R = Q**4*p**d
            if R >= limit:
                break
            yield R, Q
        Q *= p
        v += 1


def options(R,Q,limit,table):
    margin = 4*R//Q if Q >= 4 else 2*R
    lo, hi = max(16,R-margin), min(R+margin,limit-1)
    # For U=t^4 at zero excess, X_i >= t >= floor(lo^(1/4)).
    narrow = 2*(R-1)//root(lo,4)
    for t in range(root(max(lo,R-narrow)-1,4)+1,root(min(hi,R+narrow),4)+1):
        yield t**4
    if table is not None:
        yield from table[bisect_left(table,lo):bisect_right(table,hi)]
        stop = 30
    else:
        stop = hi.bit_length()
    for b in range(17,stop):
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
    verify([2], 1 << 1026, None)
    # Table of every degree >= 30, including composite bases.
    limit = 1 << 562
    max_base = root(limit-1,30)
    powers = []
    for t in range(2,max_base+1):
        z = t**30
        while z < limit:
            powers.append(z)
            z *= t
    powers.sort()
    print('odd pair, maximum first base',max_base,'table entries',len(powers))
    # Allow all odd bases, including composites, on the first side too.
    verify(range(3,max_base+1,2),limit,powers)
