"""Reparametrize by (m,d), tabulate small bases, and check larger powers."""
from bisect import bisect_left, bisect_right
from math import isqrt


def root(n, k):
    if k == 4:
        return isqrt(isqrt(n))
    if n < 1 << k:
        return 1
    # Initialize from leading bits only. Make t a certified upper bound.
    shift = max(0,n.bit_length()-64)
    lead = n >> shift
    whole, rem = divmod(shift,k)
    estimate = lead**(1.0/k) * 2.0**(rem/k)
    t = int(estimate*(1+2**-35)*2**48)+1
    t = max(1, (t << whole) >> 48)
    while t**k < n:
        t += 1+(t>>34)
    while True:
        u = ((k-1)*t + n//t**(k-1))//k
        if u >= t:
            assert t**k <= n < (t+1)**k
            return t
        t = u


def first(all_seconds=False):
    # m=4v-15d, d=m mod 4, d<13m. Relax all bit limits.
    for p in range(2, 65537):
        if any(p%j == 0 for j in range(2, isqrt(p)+1)):
            continue
        limit = 1 << (88 if p == 2 or all_seconds else 48)
        m = 1
        while p**m < (1 << 244):
            for d in range(m%4, 13*m, 4):
                R = p**(16*d+m)
                if p**m >= limit and R >= 1 << 244:
                    break
                if d or p**m < limit:
                    yield R, p**((15*d+m)//4)
            m += 1


def large_degrees():
    # q>65536 and b>=17 imply U>2^242. So q^n<2^87 and n<=5.
    return sorted(16*f+n for n in range(1,6)
                  for f in range(n%4, 13*n, 4) if f)


def options(R,Q,small,degrees):
    margin = 4*R//Q if Q>=4 else 2*R
    lo, hi = max(16,R-margin), R+margin
    # Zero excess gives either t^4 < 2^242 or t^4=q^n < 2^87.
    for t in range(min(1<<61,root(hi,4)),1,-1):
        U = t**4
        if U < lo:
            break
        yield U
    yield from small[bisect_left(small,lo):bisect_right(small,hi)]
    for b in degrees:
        if hi <= 1 << (16*b):
            break
        t = root(hi,b)
        while t>65536 and t**b>=lo:
            yield t**b
            t -= 1


def main():
    rows = list(first())
    degrees = large_degrees()
    # Allow either parity of the first base when building the second table.
    small = sorted(set(R for R,Q in first(True) if R!=Q**4))
    tests = integer = possible = 0
    for R,Q in rows:
        for U in options(R,Q,small,degrees):
            if R == U:
                continue
            tests += 1
            g = abs(U-R)
            if 2*(U-1)%g:
                continue
            integer += 1
            for delta in (1,2):
                Xj,rem = divmod(delta*(U-1),g)
                Xi = Xj-delta if U>R else Xj+delta
                if not rem and Xi>0 and Xj%Q==0:
                    print("unresolved",R,Q,U,Xi,Xj)
                    possible += 1
    print("large degrees",*degrees)
    print("first rows",len(rows),"tabulated powers",len(small))
    print("candidate tests",tests,"exact double divisions",integer,"possible",possible)
    if possible:
        raise ArithmeticError("unresolved pair")


if __name__ == "__main__":
    main()
