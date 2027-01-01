"""Cross-check the denominator identities independently with integer arithmetic."""
from math import gcd, prod

LIMIT = 512


def radical(a):
    p, r = 2, 1
    while p*p <= a:
        if a % p == 0:
            r *= p
        while a % p == 0:
            a //= p
        p += 1
    return r*a


def check(x, y, rad):
    a = (x, x+1, x+2)
    b = (y, y+1, y+2)
    g = [gcd(u, v) for u, v in zip(a, b)]
    d = [u//w for u, w in zip(a, g)]
    n = [v//w for v, w in zip(b, g)]
    P, Q, G, D, N = map(prod, (a, b, g, d, n))
    delta, M = y-x, gcd(P, Q)
    Z = prod(w//gcd(w, u*v) for w, u, v in zip(g, d, n))
    assert D*G == P and N*G == Q and 2*delta % G == 0
    fwd = all(v % rad[u] == 0 for u, v in zip(a, b))
    back = all(u % rad[v] == 0 for u, v in zip(a, b))
    assert fwd == (pow(delta, D.bit_length()-1, D) == 0)
    assert back == (pow(delta, N.bit_length()-1, N) == 0)
    A, B = P//M, Q//M
    for k in (0, 1, 2, 4, delta.bit_length()):
        assert G % gcd(delta, pow(D*N, k, delta)) == 0
        assert P % (D*gcd(delta, pow(A*B, k, delta))) == 0
        if delta % 2 == 0:
            R = prod(u//gcd(u, v**(k+1)) for u, v in zip(a, b))
            S = prod(v//gcd(v, u**(k+1)) for u, v in zip(a, b))
            assert R*gcd(D, delta**k) == D and S*gcd(N, delta**k) == N
    if delta % 2 == 0:
        assert D*Z*gcd(D, delta)*gcd(N, delta) == P
    R2 = prod(u//gcd(u, v**2) for u, v in zip(a, b))
    S5 = prod(v//gcd(v, u**5) for u, v in zip(a, b))
    assert P**5 * R2**4 * S5 % (D**9 * Q * Z**4) == 0
    return fwd, back, gcd(D, N) > 1, delta % 2 == 0


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    rad = [0] + [radical(n) for n in range(1, LIMIT+3)]
    both = fwd = back = shared = count = even = 0
    for x in range(1, LIMIT):
        for y in range(x+1, LIMIT+1):
            u, v, common, aligned = check(x, y, rad)
            count += 1
            fwd += u
            back += v
            both += u and v
            shared += common and aligned
            even += aligned
    print(f"1 <= x < y <= {LIMIT}, {count} pairs, {even} of equal parity")
    print(f"Equal parity with gcd(D,N)>1 in {shared} cases")
    print(f"Support inclusions forward {fwd}, reverse {back}, both {both}. PASS.")


if __name__ == "__main__":
    main()
