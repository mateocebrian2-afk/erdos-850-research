"""Independent checks for VALUATION_COUNT.md (Claude review)."""
from fractions import Fraction as Fr
from math import gcd, ceil
import sympy as sp
# 1. Section 6 inequalities, symbolically by parity and exactly for k<=2000.
j=sp.symbols('j')
for par,kk,hh in (("even",j+2,sp.Rational(3,2)*(j+2)),("odd",j+3,(3*(j+3)+1)/sp.Integer(2))):
    th=(hh+3)/((hh+1)*(kk+2));C=(hh-1)*(hh-2)/2
    diff=sp.expand(sp.cancel((kk-2+th-C*(1-kk*th))*(hh+1)*(kk+2)))
    print(par,"(h+1)(k+2)*difference =",diff)
for k in range(2,2001):
    h=ceil(Fr(3*k,2));th=Fr(h+3,(h+1)*(k+2));C=Fr((h-1)*(h-2),2)
    assert Fr(1,h)<th<Fr(1,k) and k-2+th>C*(1-k*th)
print("Section 6 inequalities hold for 2<=k<=2000; theta(2), theta(3) =",Fr(6,16),Fr(8,30))
E=Fr(5,19);B=1-3*E
assert B<E and Fr(1,5)<E and 2+E==1+6*(1-3*E) and (5-7*E)/12==E  # equalities at E=5/19; strict for E>5/19
print("k=3 refinement: 2+E-(1+6(1-3E)) at E=5/19 ->",2+E-(1+6*(1-3*E)),"; (5-7E)/12 - E ->",(5-7*E)/12-E,"; B-E ->",B-E)
# 2. Table of Section 5 recomputed.
rows=[(2,1,"1/16","1/16","5/8"),(2,"3/2","1/5","2/15","4/15"),(2,2,"7/16","1/8",0),(3,1,"1/64","1/64","27/32"),
 (3,"3/2","1/30","1/42","163/210"),(3,"5/3","1/22","2/77","115/154"),(3,2,"2/27","1/27","2/3"),(3,"5/2","1/7","2/35","18/35"),
 (3,3,"1/3","1/15","4/15"),(3,4,"2/3","1/21",0)]
for k,A,a,b,g in rows:
    A,a,b,g=Fr(A),Fr(a),Fr(b),Fr(g);tot=Fr(0)
    for x in range(1,300):
        for y in range(1,300):
            if gcd(x,y)==1:tot+=max(Fr(0),1-a*x-b*y-g*min(x,y))
    print("k=%d A=%s sum=%s exponent=%s"%(k,A,tot,a+A*b+A*g/k))
# 3. General weights: Theorem 2 and the general-A family.
for k in range(2,30):
    J=4*(k-1);a=b=Fr(1,J*J);g=1-Fr(J+2,J*J);tot=Fr(0)
    for x in range(1,J+3):
        for y in range(1,J+3):
            if gcd(x,y)==1:tot+=max(Fr(0),1-a*x-b*y-g*min(x,y))
    assert tot==1 and a+b+g/k==Fr(1,k)-Fr(1,8*k*(k-1))
for J in range(5,40):
    a=1-Fr(2,J-1);b=Fr(2,J*(J-1));tot=sum(max(Fr(0),1-a*x-b*y) for x in range(1,4) for y in range(1,J+3) if gcd(x,y)==1)
    assert tot==1
print("Theorem 2 weights (k<30) and general-A weights (5<=J<40): sums exactly 1")
