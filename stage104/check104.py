#!/usr/bin/env python3
"""Independent integer checks. No inputs from here are used by Lean."""
from itertools import product
from math import gcd, lcm, prod


def remainders():
    rows = 0
    for m in range(2, 28):
        for b in range(2, m + 1):
            for k in range(1, 1 + 756*b**5 // m**7):
                z = k * m**10
                assert all((z + h) % b**10 for h in (-2, -1, 1, 2))
                rows += 1
    print(rows, "triples (m,b,k) and", 4*rows, "nonzero remainders")


def unsorted():
    for side in (0, 2):
        tried, survivors = 0, []
        for v in product(range(1, 28), repeat=3):
            s = prod(v)
            if s == 1:
                continue
            bound = 756*(s//v[side])*s**2
            m = max(v)
            i = v.index(m)
            for k in range(1, 1+bound//m**10):
                tried += 1
                y = k*m**10-i
                if all((y+j) % z**10 == 0 for j,z in enumerate(v)):
                    assert s <= 2
                    survivors.append((y,v))
        print("side", side, "tested", tried, "nontrivial candidates,",
              len(survivors), "pass the divisibilities, all with product 2")


def identities():
    count = 0
    zeros = []
    for y in range(2, 513):
        Y = y+1
        T = y*(y+2)
        for x in range(1, y):
            count += 1
            X = x+1
            G = gcd(X,Y)
            n,d = Y//G,X//G
            for k in (2,3,4,6):
                E = lcm(y//gcd(y,x**k), (y+2)//gcd(y+2,(x+2)**k))
                C = 2*E
                J, rem = divmod(C*(n-d)**k,T)
                assert rem == 0
                assert ((k*n+d)*J + (-1)**k*C*d**(k+1)) % (n*n) == 0
                if k != 3:
                    continue
                A = 3*n*n+6*d*d-8*n*d-G*G*d**4
                assert C*A % T == 0
                if A:
                    assert G*G < 3*C or n*n < C*d**4
                    assert G*G < 3*C or G**4 < C**3*d**4
                elif pow(G,n,n) == 0:
                    zeros.append((x,y))
    assert zeros == [(2,8)]
    print(count, "pairs with 0 < x < y <= 512 checked at exponents 2, 3, 4 and 6")
    print("Cubic zeros with all primes of n in G in this range", zeros)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    remainders()
    unsorted()
    identities()
    print("PASS")
