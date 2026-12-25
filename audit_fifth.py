"""Cross-check HIGH_FIFTH.md using a different enumeration and interval test."""
from math import isqrt
from bisect import bisect_left, bisect_right

LIMIT = 1 << 1012
# Include every base up to 256 and every degree >= 21 for the second ratio.
small = set()
for base in range(2,257):
    n = base**21
    while n <= LIMIT:
        small.add(n)
        n *= base
small = sorted(small)


def root(n,k):
    # Floating point only supplies an initial guess. Certify the integer
    # floor with consecutive integer powers before using it.
    if k==4:
        return isqrt(isqrt(n))
    t = int(n**(1.0/k))
    while t**k > n:
        t -= 1
    while (t+1)**k <= n:
        t += 1
    assert t**k <= n < (t+1)**k
    return t


def options(R,Q):
    # In a match U=t^4 with t=q^w implies t divides X_i.
    # Thus |t-R^(1/4)| <= 2t/X_j <= 6.
    u = root(R,4)
    for t in range(max(2,u-6),u+7):
        yield t**4
    # Use a wider interval than 2(R-1)/(Q-2) when Q > 2.
    margin = 4*R//Q if Q>=4 else 2*R
    lo, hi = max(1,R-margin), R+margin
    assert hi <= LIMIT
    yield from small[bisect_left(small,lo):bisect_right(small,hi)]
    k = 21
    while (1 << (8*k)) < hi:
        top = root(hi,k)
        while top>256 and top**k >= lo:
            yield top**k
            top -= 1
        k += 1


def first():
    # Allow all powers of 2. Also include the tiny fourth-power case.
    for a in range(4,1011):
        yield 1 << a, 1 << ((5*a+20)//21)
    yield 81,3
    yield 625,5
    # All odd prime powers E < 2^48 with base <= 65536. For large E,
    # p^d=E and p^(5d)<=Q<2^24 E^(9/2) give a short range.
    for p in range(3,65537,2):
        if any(p%f==0 for f in range(3,isqrt(p)+1,2)):
            continue
        E = p
        while E < 1<<48:
            # Relax both upper bounds with an extra factor of two.
            Q = E**5
            top = (2**21*E**7 if E<65536 else 2**25*E**4*isqrt(E*4))
            while Q <= max(top,1<<32) and Q < 1<<240:
                yield E*Q**4,Q
                Q *= p
            E *= p


def check():
    rows = tests = exact = positive = 0
    for R,Q in first():
        rows += 1
        for U in options(R,Q):
            if R==U:
                continue
            tests += 1
            # 2 X_j / gap = 2(U-1)/|U-R|. Allow both gaps.
            d = abs(U-R)
            if (2*(U-1)) % d:
                continue
            exact += 1
            for gap in (1,2):
                Xj,rem = divmod(gap*(U-1),d)
                if rem or Xj<1 or Xj%Q:
                    continue
                Xi = Xj-gap if U>R else Xj+gap
                if Xi<1:
                    continue
                print("possible",R,Q,U,Xi,Xj)
                positive += 1
    print("first_rows second_tests exact_double_divisions possible")
    print(rows,tests,exact,positive)
    if positive:
        raise ArithmeticError("unresolved pair")


if __name__ == "__main__":
    check()
