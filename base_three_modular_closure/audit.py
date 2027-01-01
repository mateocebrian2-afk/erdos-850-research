#!/usr/bin/env python3
"""Independent exact enumeration of the original simultaneous modular equations.
Positive exponent representatives preserve powers even when a base is zero.
a = 1 or 17 mod 24 follows from a=1 mod 8 and 3 not dividing a.
"""
from itertools import product

def local(p,a,u,d,e,x,j):
    A=pow(3,a,p)
    U=pow(2,u,p)
    right=set()
    center=set()
    start=1 if p==5 else 0
    for B,C in product(range(start,p), repeat=2):
        if B==C==0:
            continue
        if (4*B*pow(C,d,p)-(A+1))%p:
            continue
        if (pow(B,e,p)*C-(3*U+1))%p:
            continue
        right.add((B*C)%p)
    for s,t in product(range(start,p), repeat=2):
        if s==t==0:
            continue
        if (pow(s,x,p)*t-(2*A+1))%p:
            continue
        if (s*pow(t,j,p)-(6*U+1))%p:
            continue
        center.add((s*t)%p)
    return any((3*q*w+3*U-A)%p==0 for q,w in product(right,center))

grid=product([1,17], range(1,13,2), range(1,13), range(1,13),
             range(2,13,2), range(1,13,2))
total=0
counts=[0,0,0]
for row in grid:
    total+=1
    for i,p in enumerate((5,7,13)):
        if not local(p,*row):
            break
        counts[i]+=1
assert total==62208
assert counts==[7776,1008,0]
print("parameter classes:", total)
for p,count in zip((5,7,13),counts):
    print("surviving through modulus",p,":",count)
