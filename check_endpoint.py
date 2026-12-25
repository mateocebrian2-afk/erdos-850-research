"""Exact checks for ENDPOINT_GAP.md. Run with Python 3 and SymPy, assertions on."""
from fractions import Fraction as F
import sympy as s

X, H, c, Q, W = s.symbols('X H c Q W')


def side(x, t, q):
    r = 1 + (x-t)*H
    j = t**2*H-x-t
    e, u, l = r/q**4, j/q**2, x/q
    B = t**2*e
    T = B*q-u*l
    V = (B*l-u*T)*T-t*B**2
    D = x**2-t*j
    P = t**2*x*D*r-j*D**2-t**5*r**2
    assert s.cancel(T-D/q**3) == 0
    assert s.cancel(V/e**2-P/r**2) == 0
    return r, j, e, u, V, P


R, J, E, u, V, P = side(X,c,Q)
U, L, B, v, Z, D = side(X-c,-c,W)
A = s.expand(J**2*U-L**2*R)
G = s.expand(P*U**2-D*R**2)
assert s.cancel(B*u**2-E*v**2-E*B*A/(R*U)) == 0
assert s.cancel(B**2*V-E**2*Z-(E*B)**2*G/(R*U)**2) == 0

# Cancel the two main terms without expanding a large polynomial power.
a, b, w, m, k = s.symbols('a b w m k')
C, K = m*a/w, m**2*b/w**2
N = (w*k**16/m**16)*C**4*K**6
target = 2**18*c**38*k**16
ratio = (a/(c**5*H**3))**4*(b/(-8*c**3*X**5*H**3))**6*((X*H)**2/w)**15
assert s.cancel(N/target-ratio) == 0

for name, poly, main, bound in [
        ('A', A, c**5*H**3, 2**8), ('G', G, -8*c**3*X**5*H**3, 2**16)]:
    terms = s.Poly(poly,H,X,c).terms()
    mass = sum(abs(int(coef))*2**r for (i,j,r),coef in terms)
    assert mass < bound
    for (i,j,r),coef in s.Poly(poly-main,H,X,c).terms():
        if name == 'A':
            assert i <= 2 and i+j <= 3
        else:
            assert ((i==5 and j<=1) or (i==4 and j<=2) or
                    (i==3 and j<=4) or (i<=2 and i+j<=8))
    print(name, 'terms',len(terms),'weighted sum',mass)

# X^2 > R^(3/4)/2^b. The code uses rational margins throughout.
for h,z in [(1,1),(2,2)]:
    assert F(99,100)*z*2**6 > F(84,10)*h**3*F(1001,1000)**2
assert F(99,100)*2**15 > F(84,10)*17**2
assert F(1001,1000)**2 < 2
assert 128*F(1000,999) < 2**8
assert F(1000,999)**2 * 4 < 8
for odd, b, error_bits, rho_bits in [(True,6,32,80),(False,15,62,160)]:
    # H^2/X^4 <= 2^(1+3b) rho. G has a factor 8 in the denominator.
    assert 16-3+1+3*b <= error_bits
    assert 8+8 <= error_bits and 8+3 <= error_bits
    eps = F(2**error_bits,2**rho_bits)
    assert (1+eps)**25-1 < 32*eps
    for h,k,step in ([(1,1,1),(2,1,2**14)] if odd else [(1,1,1),(1,16,1)]):
        target = 2**18*h**38*k**16
        assert target % step == 0 and target*32*eps < step
        print('h',h,'kappa',k,'error below',target*32*eps,'step',step)

y = s.Symbol('y')
t = y+6
assert all(x>0 for x in s.Poly((t-2)*(t**4-(t-1)**4)-2*(t**4-1),y).all_coeffs())
assert 17*19>322 and 3*2**320<2**322 and 3*2**640<2**642
print('all endpoint checks passed')
