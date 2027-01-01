#!/usr/bin/env python3
"""Exact finite checks for the two final squarefree-gap partitions.
No primality or probabilistic tests are needed for these certificates.
"""
from itertools import product

hits = []
for v, J, K in product(range(3, 15), range(1, 80, 2), range(1, 31)):
    M = 2**v
    r = 3*M - 1
    if (1+J*M) % 3 or K*M <= J or (K*M-J) % 3:
        continue
    C = (1+J*M)//3
    n = (K*M-J)//3
    ell = 2*n+1
    if n < 5 or n % 4 != 1 or ell > 13160:
        continue
    if C >= 9*r or C % 8 != 3 or C in (3, r):
        continue
    if (C-1) % (2*ell):
        continue
    hits.append((v,J,K,r,C,n,ell))
assert hits == [(3,25,5,23,67,5,11)]
print("same-position bounded candidates:", hits)
for v,J,K,r,C,n,ell in hits:
    U = r**n+3*C
    assert 2**22 < U < 2**23
    assert U & (U-1)
    print("non-power of 2:", U)

rows = [(3,29,18),(4,29,13),(5,29,10),(6,43,39),(7,29,9),(8,29,15)]
for v,modulus,expected in rows:
    r = 3*2**v-1
    Q,rem = divmod(r**19+1,r+1)
    assert rem == 0
    assert Q % modulus == expected
    assert expected not in {pow(x,7,modulus) for x in range(modulus)}
    print("singleton-t:", v, r, modulus, expected, "not a seventh power")

print("All finite certificates passed.")
