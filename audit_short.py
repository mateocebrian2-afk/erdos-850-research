"""Independent tuple count, digit lifting through 32 and log comparison."""
import sys
from pathlib import Path
from math import gcd
from collections import Counter
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Enable assertions")


def ceillog(n):
    k = 0
    while 2**k < n:
        k += 1
    return k


def height(T, R, a, b):
    t, r, v = T//2, R//2, R+b
    d = t-a
    L = v
    while L*a < v*t:
        L += v
    # Number of nonnegative input powers above the leading X-degree d-1.
    N = sum(min(t-1, d*(L-ell)//v)-d+1 for ell in range(L-v+1))
    D = ((v-1)*(d-1)+gcd(d, v)-1)//2
    k = 0
    while (k+1)*(v*t-r*d) <= L*d:
        k += 1
    # Directly bound the number of paths by the geometric majorant.
    c = 4+k*(2*ceillog(d)+9)
    assert 2*d**(2*k)*(1+4*((320**(k+1)-1)//319)) <= 2**c
    e = 2+ceillog(N)+c
    P = (D*e)//(N-D)+1
    assert (P-1)*(N-D) <= D*e < P*(N-D)
    norm = P+ceillog(N)+c
    return max(d*(norm+6*k+11+ceillog(k+2)), 2+t*(2*ceillog(T)+norm)+3*L)


def rows():
    primes = [n for n in range(5, 650, 4) if all(n%k for k in range(2, n))]
    table = {w: [p for p in primes if w%p == 0] for w in range(2, 650, 2)}
    for T in range(8, 650, 2):
        for R in range(2, 650, 2):
            h = gcd(T, R)
            i, j = T//h, R//h
            if (i*j)%2 == 0 or T*j >= 650:
                continue
            for a in range(1, T//6+1):
                if T <= 6*a or gcd(T, a) != 1:
                    continue
                for b in range(1, 650, 2):
                    W = (T+a)*j+3*b*i
                    if W >= 650:
                        break
                    if gcd(R, b) > 1:
                        continue
                    allowed = [p for p in table[W] if i*j%p and W//gcd(W, b*h)%p == 0
                               and (p-1)//gcd(p-1, h)%2 == 0]
                    if len(allowed) >= 2:
                        assert len(allowed) == 2 and (17 if W == 442 else 5) in allowed
                        yield W, h, i, j, a, b, height(T, R, a, b)


def initial(row):
    W, h, i, j, a, b, H = row
    R = h*j
    v = b+R
    p = 17 if W == 442 else 5
    beta = b*i
    assert (R*beta)%p and W%p == 0 and W%(p*p)
    lower = max(7**(h*i//2), 7**a*3**v)
    B = 4 if p == 17 else 2
    u = (-(W//p)*pow(beta, -1, p))%p

    def admissible(z, q):
        return pow(1+p*z, W-beta, p*p*q) == pow(1-p*z, beta, p*p*q)

    q = p
    assert admissible(u, q) and (pow(B, R, q)+1)%q == 0
    for N in range(1, 33):
        if lower >= 3*W*q:
            lower = max(lower, min(B, q-B)**v)
        if N == 32:
            break
        c = q*p
        u, = [k for k in range(u, c, q) if admissible(k, c)]
        B, = [k for k in range(B, c, q) if (pow(k, R, c)*(1+p*u)**2+1-p*u)%c == 0]
        q = c
    assert lower >= 3*W*p**64


def read(path):
    data = Path(path).read_bytes()
    print("SHA256", sha256(data).hexdigest())
    return [tuple(map(int, x.split())) for x in data.splitlines()]


if __name__ == "__main__":
    inputs, lift1, lift2 = (read(x) for x in sys.argv[1:])
    assert inputs == sorted(rows())
    assert lift1 == lift2 and [x[:7] for x in lift1] == inputs
    for row, result in zip(inputs, lift1):
        initial(row)
        w, h, i, j, a, b, H, goal, count, checksum = result
        p = 17 if w == 442 else 5
        factor = 8 if p == 17 else 4
        assert h%4 == 2 and gcd(h*j, p-1) == 2
        assert goal >= 64 and factor*(goal-16) >= H
        assert count == ceillog(goal)-5 and 0 <= checksum < 1000000007
        assert p**16 > 3*w
    print("Tuple counts", sorted(Counter(x[0] for x in inputs).items()))
    print("Total", len(inputs))
    print("Maximum H", max(x[6] for x in inputs))
    print("Maximum goal", max(x[7] for x in lift1))
    print("Checks per implementation", sum(x[8] for x in lift1))
    print("All tuples excluded")
