#!/usr/bin/env python3
"""Exact bounded proximity certificate. The upper bound N<=392 is analytic,
proved in README using the explicit cited Rhin/Lagarias inequality."""
assert 3**100 > 4800*800**14
assert 51**14 < 9*50**14
rows=[]
for N in range(8,400,8):
    P=3**N
    u=P.bit_length()-1
    if u%2==0:
        u-=1
    Q=2**u
    assert u%2==1 and Q<P<4*Q
    left=(P-Q)*(3**(N//4)-2)
    right=2*Q
    assert left>=right, (N,u)
    rows.append((N,u))
assert len(rows)==49
print("checked all",len(rows),"maximal odd exponents; no pair satisfies the required proximity")
