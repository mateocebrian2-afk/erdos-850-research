"""Small primes for DYADIC_EXTENSION.md. Integer arithmetic only."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

limit = 10**6
prime = bytearray([1]) * (limit + 1)
for i in range(2, isqrt(limit) + 1):
    if prime[i]:
        for j in range(i*i, limit + 1, i):
            prime[j] = 0


def check_powers(p):
    # Round each multiplication down to 65 significant bits.
    unit = 1 << 64
    m = unit
    for n in range(1, 8000):
        x = m * p
        m = x >> (x.bit_length() - 65)
        if m - unit <= 1 << 27 or 2*unit - m <= 1 << 27:
            # Fallback to exact arithmetic near either boundary.
            a = p**n
            lo = 1 << (a.bit_length()-1)
            assert min(a-lo, 2*lo-a) * (1 << 40) > a, (p, n)


def check_small(p, s):
    count = 0
    for d in range(1, 16):
        T = (1 << s) * p**d
        for e in (-1, 1):
            v = (2*T+e)*(T+e)
            for b in range(1, max(5, (2*d+5)//3)+1, 2):
                a = 1 + p**b * v
                assert a & (a-1), (s, p, d, b, e)
                count += 1
            if s == 4 and e == -1:
                for b in range(1, d, 2):
                    a = v + p**b
                    assert a & (a-1), (s, p, d, -b, e)
                    count += 1
    return count


for s in (3, 4, 5):
    count = direct = 0
    for p in range((1 << s)-1, limit+1, 2 << s):
        if prime[p]:
            count += 1
            direct += check_small(p, s)
            check_powers(p)
    print("s", s, "primes", count, "direct", direct, "power tests", 7999*count)
