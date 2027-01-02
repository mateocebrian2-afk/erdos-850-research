#!/usr/bin/env python3
"""Independent integer tests on a larger class than matched triples.

Only the local support condition is imposed for the individual gcd test.
All identities use positive starts of equal parity. No primality database.
"""
from math import gcd, prod


def factor(n):
    f = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = 1
    return f


def run(bound=1024):
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    count = local = overlap = shared = excess = 0
    facts = [factor(k) for k in range(1, bound+3)]
    for y in range(8, bound+1):
        Y = y+1
        Q = Y**3-Y
        for x in range(6+y%2, y, 2):
            X = x+1
            E = gcd(x, 2)
            G = prod(gcd(x+i, y+i) for i in range(3))
            D = (X**3-X)//G
            N = Q//G
            L = gcd(N, (y-x)**2)
            W = 5*X**2-1
            F = X**5-5*X**3+W*Y
            T = prod(gcd(y+i, (x+i)**3) for i in range(3))
            S = Q//T
            assert T*S == Q and S*L == N
            t, r = divmod(E*(y-x), G)
            assert not r
            c, r = divmod(E*F, T)
            assert not r and c > 0
            assert L*c == E*D*(X**2+1)+t*W
            assert ((5*X**2-4)*L*c-4*t) % D == 0
            assert 4 % gcd(D, L*c) == 0
            count += 1
            for i, h in enumerate((x*x+5*x+5, X*X-5, (x+2)**2-5*(x+2)+5)):
                a, b = x+i, y+i
                assert F == a**3*h+b*W
                odd_a = a // (a & -a)
                G_i = gcd(b, a**3)
                f_i = (5*a**3 + (1 if i == 1 else 4)*b)//G_i
                assert gcd(odd_a, c) == gcd(odd_a, f_i)
                fa, fb = facts[a-1], facts[b-1]
                e = b//gcd(b, a**3)
                if fb.keys() <= fa.keys():
                    assert (5*E) % gcd(e, c) == 0
                    local += 1
                    excess += int(e > 1)
                for p in fa.keys() & fb.keys():
                    if p > 5:
                        shared += 1
                        if c % p == 0:
                            assert fb[p] == 3*fa[p]
                            overlap += 1
    cases = 0
    for j in range(1, 8):
        for u in range(1, 8):
            if j*u >= 8:
                continue
            for P in range(2, 64):
                assert j*u*P**2+2*j*P+8*u*P != 8*P**2+2*u**2+j*u
                cases += 1
    print(f"Same parity, 6 <= x < y <= {bound}. Pairs checked: {count}")
    print(f"Odd part gcd identities checked: {3*count}")
    print(f"Rows with upper support included: {local}, positive cubic excess: {excess}")
    print(f"Shared prime occurrences above 5: {shared}, also dividing c: {overlap}")
    print(f"Fifth-power coefficient triples checked: {cases}")
    print("PASS. Auxiliary arithmetic tests only. No assumption of a match.")


if __name__ == "__main__":
    run()
