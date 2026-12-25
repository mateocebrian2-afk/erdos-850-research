"""Verify the polynomial bound and the numerical margins in SYMMETRIC_GAP.md."""
import sympy as s
from fractions import Fraction as F

X,H,c=s.symbols('X H c')
def side(x,c):
    R=1+(x-c)*H
    J=c**2*H-x-c
    D=x**2-c*J
    return R,c**2*x*D*R-J*D**2-c**5*R**2

R,A=side(X,c)
U,B=side(X-c,-c)
G=s.Poly(A*U**2-B*R**2,H,X,c)
Q=s.Symbol("Q")
J=c**2*H-X-c
Jp=c**2*H-(X-c)+c
E=R/Q**4
u=J/Q**2
l=X/Q
T=c**2*E*Q-u*l
V=(c**2*E*l-u*T)*T-c**5*E**2
assert s.expand(J-X**2*H+(X+c)*R)==0
assert s.cancel(J**2/R-Jp**2/U-c*(H*J**2-6*R*J-9*c*R)/(R*U))==0
assert s.cancel(Q*T-l**2+c*u)==0
assert s.cancel(Q*(T*l+c**3*E)-l**3-c*T)==0
assert s.cancel(V/E**2-A/R**2)==0
assert s.expand(G.as_expr()).coeff(H,5)==c**10-2*c**9*X
assert s.expand(G.as_expr()).coeff(H,4)==6*c**9-22*c**8*X+22*c**7*X**2
# Triangle inequality term-by-term. Normalize the top two layers by
# h^9 X H^5 and the rest by h^3 X^5 H^3. Use H>=1000X and X>=2^50.
totals=[F(0),F(0)]
for (i,j,k),coeff in G.terms():
    group=int(i<4)
    a,b,d=[(5,1,9),(3,5,3)][group]
    assert i<=a and i+j<=a+b
    totals[group]+=F(abs(int(coeff))*2**max(k-d,0),1000**(a-i)*2**(50*(a+b-i-j)))
assert totals[0]<F(5,2) and totals[1]<F(41,5)
assert F(5,2)*F(1001,1000)**5*F(1000,999)**2 < 3
assert F(41,5)*F(1001,1000)**5*F(1000,999)**2 < F(42,5)
# Preliminary bounds, then the lower order term in the final comparison.
assert 2*402**2*F(1000,999)+12*402+36 < 2**19
assert 2**19*17*F(100,49) < 2**26
assert 763**5 < 2**56
assert 3*2**9*17**2*F(5,4)**4*100 < 2**37
assert (F(42,5)*F(100,99))**3*F(101,100)**2 < 640
assert F(1001,1000)*(640*2**12)**2<2**44
assert F(1001,1000)**3*F(1000,999)<F(101,100)
assert F(1001,1000)/F(999,1000)<F(101,100)
print('polynomial terms',len(G.terms()))
print('normalized bounds below 5/2 and 41/5')
print('all constant checks passed')
