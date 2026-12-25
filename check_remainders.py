"""Exact identities and margins for REMAINDER_BOUNDS.md. Keep assertions on."""
from fractions import Fraction as F
import sympy as s

X,H,c,M,A,t,z,sigma,k = s.symbols('X H c M A t z sigma k')
def side(x,c):
    R=1+(x-c)*H
    J=c**2*H-x-c
    D=x**2-c*J
    P=c**2*x*D*R-J*D**2-c**5*R**2
    return R,J,D,P

R,J,D,P = side(X,c)
U,Jp,Dp,Pp = side(X-c,-c)
def mod_first(expr):
    return s.cancel(expr.subs({X:0,H:1/c}))
def mod_second(expr):
    return s.cancel(expr.subs({X:c,H:-1/c}))
assert (mod_first(U),mod_first(Dp))==(1,4*c**2)
assert (mod_second(R),mod_second(D))==(1,4*c**2)
G=s.expand(P*U**2-Pp*R**2)
assert sum(abs(int(a))*2**r for (i,j,r),a in s.Poly(G,H,X,c).terms())==50500
for (i,j,r),a in s.Poly(G+8*c**3*X**5*H**3,H,X,c).terms():
    assert ((i==5 and j<=1) or (i==4 and j<=2) or
            (i==3 and j<=4) or (i<=2 and i+j<=8))

B=t*A*c**2
Z=z*A*c**2*M
K=-k*c**5*M**2
C2=sigma*c**4*M**2
An=A**2/c*(-19*c**3)+2*A*B
Bn=A**2/c*(-40*c**5)+B**2
Zn=(Z**2+A**2/c*K)/M
assert s.cancel(Bn/(An*c**2)-(40-t**2)/(19-2*t))==0
assert s.cancel(Zn/(An*c**2*M)-(k-z**2)/(19-2*t))==0
assert s.cancel((K+c*C2)/M/(-19*c**5*M)-(k-sigma)/19)==0
Y=Z**2-A**2*C2-2*B*M*Z
assert s.cancel(Y/(A**2*c**4*M**2)-(z**2-sigma-2*t*z))==0
assert s.expand((40-t**2)-2*(19-2*t)-(2+t*(4-t)))==0
assert s.expand(5*(19-2*t)/2-(40-t**2)-(t-s.Rational(5,2))**2)==s.Rational(5,4)
assert 1-F(5,14)-F(1,100*196)>F(64,100)
assert F(361*5,14)<129
print('Cross congruences, polynomial weights and recurrence identities checked')

# Linear exponent inequalities on the entire parameter interval.
for b in (F(41,182), F(5,22)):
    a=1-4*b
    gamma=3*a-b
    theta=(2+4*a)/3
    d=(1-14*gamma)/3
    assert (182*b-41)/3==d and gamma>=0 and d>=0
    assert b-2*a>=F(3,8)*d and b>=F(15,8)*d
    assert 1-theta>=F(7,4)*d and F(1,3)-2*gamma>=2*d
    assert 1-theta-2*gamma>=d
    assert F(16,3)*b-1-2*gamma>=d
    assert 2*gamma+F(4,3)*(2+2*gamma)-3==-d
assert (182*F(5,22)-41)/3==F(4,33)
assert (182*F(19,84)-41)/3==F(1,18)
print('Uniform exponent inequalities checked')

u=F(1001,1000)
v=F(999,1000)
assert 2*66**2/v+12*66+36 < 2**14
assert 2**14*u/F(49,100)<2**18
assert 2**14*17/F(49,100)<2**24
assert u**3/v<F(101,100)
assert (F(101,100)*32*17)**2<128**3
assert F(93,100)**2>6*u/16+18*u/2**90
assert 1024*F(1,2**18)**2+8*u <17
assert 1-F(34,2**18)>F(99,100)**3
assert F(1001,1000)/2**18 < F(1,100000)
assert 2**13*u**2/8**6 < 1 and 256*F(1,2**87)<F(1,8**6)
assert (F(101,100)*8/8**3)**2<F(1,100)
assert F(3*16,8**4*2**100)+F(84,10)*128/2**87 < F(1,100)
assert 361*F(101,100)**2/F(99,100)<380
assert F(99,100)**(-4)<F(105,100)
assert u*8/8**3+u < F(102,100)
assert 2*F(102,100)**4/v**3 < F(22,10)
assert 16*u**4/v**3 < 17
for h,b0,bits in [(1,u,50),(2,u,50),(1,8201,64)]:
    step = 4 if h==2 else 1
    rho=F(1,2**bits)
    err=129*h**5*b0*(F(3*h**9,8**4)*rho**2+F(84,10)*h**3*128*rho)
    assert err<F(1,100)
    assert 380*h**16*b0<step*2**23
    large=256*h**8*b0*F(22,10)*2**31*rho
    small=256*h**8*b0*17*(8**8*rho**2+h**12*F(105,100)*rho)
    assert 23*4<31*3 and large<1 and small<1
    print('h',h,'bits',bits,'large and small bounds below',
          (large*1000).__ceil__(),(small*1000).__ceil__(),'per thousand')
assert 8192*u<8201
assert 413*4>=50*33 and 900==50*18 and 1152==64*18
assert 22*19>415 and 53*18>902
assert all(19*d>8*v for d in range(1,5) for v in range(1,11) if 5*d>2*v)
assert all(19*d>8*v for v in range(1,12) for d in range(1,13) if 5*d>2*v)
print('All margins and degree cutoffs checked')
