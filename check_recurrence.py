"""Exact identities and margins in QUOTIENT_RECURRENCE.md. Enable assertions."""
from fractions import Fraction as F
import sympy as s

# Work modulo Q. X=0, H=1/c, J'=3c, U=1.
c,u,E,F2,C,K,M,A,B,L,H,X = s.symbols('c u E F C K M A B L H X')
def side(x,t):
    R=1+(x-t)*H
    J=t**2*H-x-t
    D=x**2-t*J
    return R,J,t**2*x*D*R-J*D**2-t**5*R**2
R,J,P = side(X,c)
U,Jp,Pp = side(X-c,-c)
def at_zero(v):
    return s.cancel(v.subs({X:0,H:1/c}))
assert (at_zero(U),at_zero(Jp),at_zero(Pp)) == (1,3*c,-51*c**5)
V = -c*u**4-c**3*E*u**2-c**5*E**2
C0 = F2*u**2-9*c**2*E*F2
M0 = E*F2
K0 = F2**2*V+51*c**5*M0**2
assert s.expand(K0+c*C0**2+19*c**3*M0*C0+40*c**5*M0**2)==0
G = s.expand(P*U**2-Pp*R**2)
assert sum(abs(int(a))*2**k for (i,j,k),a in s.Poly(G,H,X,c).terms())==50500
for (i,j,k),a in s.Poly(G+8*c**3*X**5*H**3,H,X,c).terms():
    assert ((i==5 and j<=1) or (i==4 and j<=2) or
            (i==3 and j<=4) or (i<=2 and i+j<=8))

A0,B0=-19*c**3,-40*c**5
An = A**2/c*A0+2*A*B
Bn = A**2/c*B0+B**2
assert s.expand(An.subs({A:A0,B:B0}))==-5339*c**8
assert s.expand(Bn.subs({A:A0,B:B0}))==-12840*c**10
for sign in [1,-1]:
    old = sign*A*C+B*M
    ell = sign*A0*C+B0*M
    assert s.cancel(old**2+A**2/c*(M*L-c*C**2)-M*(A**2/c*L+2*B*old)+B**2*M**2)==0
    assert s.cancel(old**2+A**2/c*(M*ell-c*C**2)-M*(sign*An*C+Bn*M))==0
    assert s.expand((ell**2+361*c**5*(M*ell-c*C**2))-M*(281*c**5*ell-1600*c**10*M))==0
assert s.expand(L**2+361*c**5*K-281*c**5*(K+c*C**2) -
                (L**2+80*c**5*K-281*c**6*C**2))==0
print("local expansion, both induction signs and first step checked")

# Each comparison is affine in alpha. The two endpoints suffice.
for a in [F(1,13), F(3,35)]:
    b=(1-a)/4
    d=(3-35*a)/4
    loss=3*a-b
    theta=(2+4*a)/3
    assert 9*b-2-2*loss==d
    assert b>=3*d and loss>=0 and b-2*a>=d and a>=d
    assert 2*b-5*a>=d and F(7,3)*b-5*a>=2*d
    assert 1-theta>=3*d and 1-theta-2*a>=d
    assert 6*b-1-2*a>=3*d and F(2,3)*b-a>=d
    assert 6*b-1-2*loss>=5*d and 1-theta-2*loss>=3*d
    assert F(3,2)*b>=3*d and 6*b-1>=5*d
print("uniform exponent comparisons checked")

B=F(1,25000000)
assert 25000000**13 < 2**320
assert 2**19*17*B < F(49,100)
assert (F(101,100)*32*17)**2<128**3
assert 1024*B**2+F(1001,1000)*8 < 17
assert 9216*B +34*B**3<1
assert 1-34*B**2 > F(99,100)**3
assert F(99,100)/(9*B)>10
assert 81*B+F(1001,1000)*8/F(99,100)<9
assert 730*B<F(1,10)
assert 3*9**2*730*B+2*9**4*B**2<1
assert 2*9**4*B**2<1
assert F(1001,1000)*8*F(100,86)*F(1,5000) < 1-F(99,100)**2
assert F(86,100)**2<1-F(251,1000)
assert F(1001,1000)**2*F(100,99)**6<2
assert F(1001,1000)*128<256
assert 2**13 * 2*B<1
assert 2*F(101,100)*32*F(100,99)**3*F(1,5000)<F(1,50)
for h in [1,2]:
    k1=3*h**9*F(100,99)**4
    k2=F(84,10)*h**3*128
    assert 17*(k1*B**3+k2*B)<F(1,100)
    scale=8192 if h==1 else 1
    bound=F(1001,1000)*scale*(281*h**16*F(101,100)**2*F(100,99)**6*B+
                                80*h**5*(k1*B**5+k2*B**3))
    assert bound<1
    print("h",h,"scaled absolute bound below", (bound*1000).__ceil__(),"/1000")
assert 3*2**320<2**322 and 3*2**1090<2**1092
assert 13*25>322 and 17*19>322 and 61*18>1092
assert all(25*d>9*v for d in range(1,5) for v in range(1,3*d))
print("all margin and degree checks passed")
