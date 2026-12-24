"""Generate W < 650 rows with the triangular Runge height. No dependencies."""
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def bits(x):
    return (x-1).bit_length()


def cap(t, a, v, r):
    d = t-a
    L = v*((t+a-1)//a)
    N = sum(L+1-(v*j+d-1)//d for j in range(d, t))
    D = sum(v*j//d for j in range(d))
    assert N > D and 36*(N-D) >= t*v
    k = L*d//(t*v-r*d)
    C = 4+k*(2*bits(d)+9)
    E = 2+bits(N)+C
    P = 1+D*E//(N-D)
    Q = P+bits(N)+C
    return max(d*(Q+6*(k+1)+5+bits(k+2)), 2+2*t*bits(2*t)+3*L+t*Q)


def rows():
    for W in range(2, 650, 2):
        ps = [p for p in range(5, W+1, 4)
              if W%p == 0 and all(p%q for q in range(2, isqrt(p)+1))]
        if len(ps) < 2:
            continue
        assert len(ps) == 2 and all(W%(p*p) != 0 for p in ps)
        for h in range(2, W, 2):
            if any((p-1) % (2*(h & -h)) for p in ps):
                continue
            for i in range(1, W//h+1, 2):
                T = h*i
                for j in range(1, W//T+1, 2):
                    if gcd(i, j) > 1:
                        continue
                    for a in range(1, (T-1)//6+1, 2):
                        if gcd(a, T) > 1:
                            continue
                        b, rem = divmod(W-(T+a)*j, 3*i)
                        if rem or b <= 0 or gcd(b, h*j) > 1:
                            continue
                        if any(h*i*j*b % p == 0 for p in ps):
                            continue
                        assert h%4 == 2 and (17 if W == 442 else 5) in ps
                        yield W, h, i, j, a, b, cap(T//2, a, b+h*j, h*j//2)


if __name__ == "__main__":
    for row in rows():
        print(*row)
