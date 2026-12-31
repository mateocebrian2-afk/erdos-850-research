"""Exact small-degree cross-check: shifted formula vs barycentric construction.
This test is not a uniform proof of the coefficient identification."""
from asym41 import denominator, shifted
from fractions import Fraction
from math import comb,prod
def unshift(C,j):
    return sum(c*comb(k,j)*(-1)**(k-j) for k,c in enumerate(C) if k>=j)
def weight(nodes,e):
    return Fraction(1,prod(e-f for f in nodes if f!=e))
count=0
for m in (3,5,7,11):
    for a in range(13):
        for b in range(13):
            D=denominator(m,max(a,b))
            A=shifted(m,a,b,1,D)
            B=shifted(m,b,a,-1,D)
            nodes=[m*i for i in range(a+1)]+[m*i+1 for i in range(b+1)]
            values={m*i:unshift(A,i) for i in range(a+1)}
            values.update({m*i+1:-unshift(B,i) for i in range(b+1)})
            # Equal scaled interpolation weights => exact order a+b+1.
            ratios={values[e]/weight(nodes,e) for e in nodes}
            assert len(ratios)==1 and next(iter(ratios))!=0,(m,a,b)
            count+=1
print(f"Verified {count} exact shifted-to-sparse identities, 0<=a,b<=12, m=3,5,7,11.")
