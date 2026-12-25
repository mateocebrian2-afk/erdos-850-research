"""Polynomial identities and rational margins for SIGNED_GAP.md."""
from fractions import Fraction as F
import sympy as s

# Divisibility after substituting T and the relation l^2 = c*u + Q*T.
c,u,l,Q,E = s.symbols('c u l Q E')
B = c**2*E
T = B*Q-u*l
V = (B*l-u*T)*T-c*B**2
residual = s.expand(V+c*u**4+c**3*E*u**2)
# In the ideal (E^2,Q,l^2-cu) each term vanishes.
remainder = s.expand(residual+(u**3+c**2*E*u)*(l**2-c*u))
assert all(i>=2 or j>=1 for (i,j),_ in s.Poly(remainder,E,Q).terms())
# L mod E uses the literal quotient, with the two signs reversed on side two.
F2,v,Vp,Z = s.symbols('F v Vp Z')
C = F2*u**2-E*v**2
K = F2**2*(-c*u**4-c**3*E*u**2+E**2*Z)-E**2*Vp
assert s.expand(K+c*C**2+E*F2*c*u**2*(c**2*F2+2*v**2)).coeff(E,1)==0
assert s.expand(K+c*C**2).coeff(E,0)==0
print('quotient congruence checked')

# Parity for two odd bases. Every odd fourth power is 1 mod 4.
for cc in [-2,-1,1,2]:
    for x0 in range(4):
        if abs(cc)==2 and x0%2==0:
            continue
        for H0 in [0,2]:
            def local(x,c0):
                e = (1+(x-c0)*H0)%4
                u0 = (c0*c0*H0-x-c0)%4
                t0 = (x*x-c0*u0)%2
                if abs(c0)==2:
                    assert t0==1
                    return e,u0,(-u0)%4
                v0 = ((x-u0*t0)*t0-c0)%2
                assert v0==0
                return e,u0,v0
            ee,uu,vv = local(x0,cc)
            ff,ww,zz = local(x0-cc,-cc)
            c0 = ff*uu**2-ee*ww**2
            k0 = ff**2*vv-ee**2*zz
            if abs(cc)==2:
                assert k0%4==2 and (k0+cc*c0**2)%4==2
            else:
                assert (k0+cc*c0**2)%2==1
print('odd-base parity checked')

# Recompute the polynomials and the signed identity.
X,H = s.symbols('X H')
def side(x,t):
    r = 1+(x-t)*H
    j = t**2*H-x-t
    D = x**2-t*j
    return r,j,t**2*x*D*r-j*D**2-t**5*r**2

R,J,P = side(X,c)
U,Jp,Pp = side(X-c,-c)
A = s.expand(J**2*U-Jp**2*R)
G = s.expand(P*U**2-Pp*R**2)
for pol,main,weight in [(A,c**5*H**3,242),(G,-8*c**3*X**5*H**3,50500)]:
    terms = s.Poly(pol,H,X,c).terms()
    assert sum(abs(int(z))*2**k for (i,j,k),z in terms)==weight
    for (i,j,k),z in s.Poly(pol-main,H,X,c).terms():
        if pol == A:
            assert i<=2 and i+j<=3
        else:
            assert ((i==5 and j<=1) or (i==4 and j<=2) or
                    (i==3 and j<=4) or (i<=2 and i+j<=8))
assert G.coeff(H,5)==c**10-2*c**9*X
a,g,w,M,kappa = s.symbols('a g w M kappa')
C,K = M*a/w,M**2*g/w**2
L = (K+c*C**2)/M
D = g+c*a**2
assert s.cancel(L-M*D/w**2)==0
N = (w*kappa**14/M**14)*L**2*K**6
target = 2**18*c**40*kappa**14
ratio = (D/(c**11*H**6))**2*(g/(-8*c**3*X**5*H**3))**6*((X*H)**2/w)**15
assert s.cancel(N/target-ratio)==0
assert s.cancel(D/(c**11*H**6)-(a/(c**5*H**3))**2+
                8*X**5/(c**8*H**3)*g/(-8*c**3*X**5*H**3))==0
print('signed identity and expansion bounds checked')

# The old size arguments at the enlarged exponent limit.
assert 560*13 == 130*56
assert 2**19*17*F(100,49) < 2**50  # 560*(13/56-1/7)
assert 763**13 < 2**130
assert 9216*2**80+34 < 2**130
assert (F(101,100)*32*17)**2 < 128**3
assert 3*2**9*17**2*F(5,4)**4*100 < 2**60
assert F(84,10)*8*17**2*128*100 < 2**53
assert F(101,100)**2/F(98,100) < 2
assert F(1001,1000)**2<2 and F(1000,999)**3<2
assert F(1000,999)*128 < 2**8
assert F(1000,999)**2*4 < 8
assert F(1001,1000)**3*F(1000,999)<F(101,100)
assert F(2**6,8)*(2+F(2,2**50)) < 17
assert 8*21+40*21 < 560*2
assert 2**3*(2*2**11*F(1001,1000))**4 < 2**(19*3)
assert 2**3*(2*17)**4 < 2**(19*3)
print('size estimates checked')

for h,z,k,scale,cutoff,bits,step in [(1,1,1,6,560,24,1),(2,2,1,6,560,24,256),
                                     (1,1,1,15,1024,60,1),(1,1,16,15,1024,60,1)]:
    coef = F(1001,1000) if cutoff==560 else 17
    assert F(99,100)*z*2**scale > F(84,10)*h**3*coef**2
    rho = F(1,2**(cutoff//7))
    eps = 2**bits*rho
    small = rho/2**40
    Zmax = 2**(1+3*scale)*rho
    assert (17+2**13*small)*Zmax + 2**13*small < eps
    assert 8*small < eps
    assert (1+2**8*small)**2-1+8*2**19*rho*(1+eps) < eps
    assert (1+eps)**23-1 < 32*eps
    N0 = 2**18*h**40*k**14
    assert N0%step==0 and N0*32*eps<step
    print('h',h,'kappa',k,'error below',N0*32*eps,'step',step)
assert 30*19>562 and 3*2**560<2**562 and 3*2**1024<2**1026
print('all signed checks passed')
