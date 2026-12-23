"""Rigorous rounded-up bounds from CUBIC_SPACING.md. Python 3.8+."""
from math import gcd, isqrt
from itertools import combinations


def prime_stream():
    primes = []
    p = 2
    while True:
        if all(p % q for q in primes if q*q <= p):
            primes.append(p)
            yield p
        p += 1


def cap(v, k_min=1):
    """For V <= v and K >= k_min, return (max r, upper bound for ln(y+1)).
    None means the elementary constraints already contradict each other.
    """
    if not isinstance(v, int) or not isinstance(k_min, int) or min(v, k_min) < 1:
        raise ValueError("positive integers required")
    if k_min**3 >= 8*v:
        return None
    h = (8*v*v).bit_length()
    m = (8*v).bit_length()  # 3M = log(8V) <= m
    primorial = 1
    largest = 0
    for r, p in enumerate(prime_stream()):
        # AM-GM rounded up after taking the power, including r = 0.
        den = (3*r)**r
        c = 2 * 30**(r+4) * (r+1)**5 * h
        largest = max(largest, (c*m**r + den-1)//den)
        primorial *= p
        if (k_min*primorial)**3 >= 8*v:
            t = largest + 4
            return r, (6*v).bit_length() + 2*t*(20*t).bit_length()


def rad_table(limit):
    rad = [1]*(limit+1)
    for p in range(2, limit+1):
        if rad[p] == 1:
            for n in range(p, limit+1, p):
                rad[n] *= p
    return rad


def controls():
    # Allow unmatched supports here to exercise the identities non-vacuously.
    # Require equal parity so gcd(g0,g2) is epsilon.
    tests = 0
    for x in range(1, 201):
        e = gcd(x, 2)
        for d in range(2, 402, 2):
            y = x+d
            a = w = g = 1
            for i in range(3):
                u, v = x+i, y+i
                z = gcd(u, v)
                c = gcd(v, z**3)
                assert v//c == v//gcd(v, u**3)
                a *= v//c
                w *= z**3//c
                g *= z
                assert (v//c)*u**3 == v*(z**3//c)*(u//z)**3
            k, rem = divmod(d*e, g)
            assert not rem and w % (e**2) == 0
            delta = e*a - k**3*(w//(e**2))
            prod = y*(y+1)*(y+2)
            assert delta*prod == e*a*(prod-d**3)
            assert 0 < delta*(y+1) < 3*e*a*(x+1)
            for i, j in combinations(range(3), 2):
                num, den = (y+j)*(x+i)**3, (y+i)*(x+j)**3
                assert 0 < x*(den-num) < 6*den
            tests += 1
    print("Gap identities and spacing on same-parity pairs:", tests)
    rad = rad_table(512)
    matched = 0
    for u in range(1, 513):
        for v in range(u+1, 513):
            if rad[u] == rad[v]:
                z = gcd(u, v)
                w = z**3//gcd(v, z**3)
                assert w % rad[u//z]**2 == 0
                matched += 1
    print("Matched single coordinates for the square divisor:", matched)
    bins = [0]*4
    for x in range(1, 511):
        step = rad[x]*rad[x+1]*rad[x+2]//gcd(x, 2)
        for t in range(1, 11):
            y = x+t*step
            v = w = g = 1
            ls = []
            for i in range(3):
                a, b = x+i, y+i
                assert b % rad[a] == 0
                z = gcd(a, b)
                g *= z
                v *= b//gcd(a**3, b)
                w *= z**3//gcd(z**3, b)
                ls.append(rad[a//z])
            k = gcd(x, 2)*(y-x)//g
            assert y+1 < 6*v*(x+1)
            assert w % (ls[0]*ls[1]*ls[2])**2 == 0
            pair = min(a*b for a, b in combinations(ls, 2))
            assert (k*pair)**3 < 8*v
            bins[ls.count(1)] += 1
            if 1 in ls:
                assert y < (7 if v >= 256 else 48)*v*v
    assert all(bins)
    print("One-sided matches by number of divisibilities (0 through 3):", bins)
    assert cap(1, 2) is None
    assert cap(27)[0] == 1 and cap(28)[0] == 2  # 6^3 = 8*27
    assert cap(27, 3)[0] == 0
    assert cap(28, 3)[0] == 1
    assert 1155**2*3 > 4*1000**2
    assert 6*(1155*256+1500) < 7000*256
    assert 48*255**2 < 10**12
    for n in (10**12, 10**18):
        print("If y >", n, "and a coordinate divides, V >=", isqrt(n//7)+1)
    for v in (10**3, 10**6, 10**12, 10**18, 10**50, 10**100):
        r, bound = cap(v)
        print("V <=", v, "r <=", r, "ln(y+1) <", bound)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
