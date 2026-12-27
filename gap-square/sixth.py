"""Degree-five certificate. Run with Python 3 and SymPy."""
from fractions import Fraction as F
import sympy as s

def check(ok):
    if not ok:
        raise ArithmeticError("failed check")

w,c,u,v,t,z=s.symbols('w c u v t z')
f=1-(1-w)**6
def approximation(x):
    return x+c*x**3+2*c**2*x**5+5*c**3*x**7+14*c**4*x**9

rem=u-approximation(v)-c**5*v**5*u**2*(u**4+4*u**3*v+9*u**2*v**2+14*u*v**3+14*v**4)
check(s.rem(rem,u-v*(1+c*u**2),u)==0)
r=s.Poly(approximation(f),w)
matrix=s.Matrix([[r.nth(j-i) for i in range(6)] for j in range(6,11)])
Q=sum((-1)**i*matrix[:,[j for j in range(6) if j!=i]].det(method="domain-ge")*w**i for i in range(6))
Q=s.Poly(Q,w).primitive()[1]
prod=Q*r
P=s.Poly(sum(prod.nth(i)*w**i for i in range(6)),w)
check(all(prod.nth(i)==0 for i in range(6,11)))
P,Q=P.as_expr(),Q.as_expr()
for name,T in (("P",P),("Q",Q)):
    H=s.Poly(T,w,c,domain=s.ZZ)
    size=sum(abs(a)*2**(i+j) for (i,j),a in H.terms())
    check(H.degree(w)<=5 and H.degree(c)<=12 and size<2**96)
    print(name,"degrees",H.degree_list(),"weighted sum",size)
R=s.Poly(s.cancel((P*Q-f*(Q**2+c*P**2))/w**11),w,c,domain=s.ZZ)
check(R.degree(w)<=5)
H=s.Poly(sum(a*(2*t)**i*(1+t)**(5-i)*(-2-z)**j for (i,j),a in R.terms()),t,z,domain=s.ZZ)
check(min(H.coeffs())>0 and H.coeff_monomial(1)>0)
print("positive coefficients",len(H.coeffs()),"min",min(H.coeffs()),"constant",H.coeff_monomial(1))
cap=F(4,33)+F(47,2200)+F(105,8800)
check(cap==F(4079,26400) and cap<F(1,5)-F(1,800))
check(F(1,6)-F(13,1200)-cap==F(7,5280)>F(1,800))
check((F(15,16)*8/6)**6>2)
print("upper exponent",cap,"lower slack",F(7,5280))
