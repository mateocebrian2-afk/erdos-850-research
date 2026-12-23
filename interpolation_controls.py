"""Small exact checks for INTERPOLATION.md. Requires SymPy."""
from math import gcd,lcm,prod
import sympy as sp
from interpolation import tests
assert __debug__
m,s,t,r,u=sp.symbols('m s t r u')

# Construct columns by literal substitutions into the two polynomial rings.
def column(i,j,J,k,d):
    f=s**i*r**(J-j)
    out=[]
    c=sp.Poly(f.subs(r,1-s+t),s,t)
    e=sp.Poly(f.subs({s:(u-1)**2,r:-(1-u)*(2-u)+t}),u,t)
    for h in range(d):
        w=(k-1)*(d-h)
        out.extend(c.nth(a,h) for a in range((w+1)//2))
        out.extend(e.nth(a,h) for a in range(w))
    return out

M=sp.Matrix([column(i,j,5,15,1) for i in range(6) for j in range(6-i)]).T
det=M.det(method='domain-ge')
assert det!=0
print("k=15, d=1, slope 1:", M.shape,"determinant",det)

# One actual primitive integral solution of the Taylor constraints for each cone.
# Test divisibility even on pairs outside the cone (no size estimate used here).
for k,d,a,b,c,e in tests(15):
    mon=[(i,j) for i in range(15*d) for j in range(15*d)
         if b*(i-3*d)+a*(j-3*d)<0 and e*(i-3*d)+c*(j-3*d)<0]
    J=max(j for i,j in mon)
    M=sp.Matrix([column(i,j,J,k,d) for i,j in mon]).T
    ns=M.nullspace()
    assert len(ns)==len(mon)-M.rows
    def primitive(x):
        den=lcm(*(int(y.q) for y in x))
        return [int(den*y)for y in x]
    basis=[primitive(x)for x in ns]
    fs=[sp.Poly(sum(w*7**i*t**j for (i,j),w in zip(mon,x)),t,modulus=1019) for x in basis]
    assert max(f.degree()for f in fs)==J
    g=fs[0]
    for f in fs[1:]:
        g=g.gcd(f)
    assert g.degree()==0
    coeff=min(basis,key=lambda x:sum(map(abs,x)))
    active=[(i,j,w)for (i,j),w in zip(mon,coeff) if w]
    hits=0
    for m0 in range(2,52):
        P=m0**3-m0
        for gap in [*range(1,51),P,2*P,3*P,P//2]:
            n=m0+gap
            A,B=gap//gcd(P,gap),P//gcd(P,gap)
            X=[m0+i for i in [-1,0,1]]
            N=lcm(*[(q+gap)//gcd(q+gap,q**k) for q in X])
            Y=[B+A*(P//q) for q in X]
            G=sum(w*m0**(2*i)*A**j*B**(J-j) for i,j,w in active)
            assert all((B*N)**d*G%y**d==0 for y in Y)
            assert ((2*B*N)**d*B**J*B**(3*d)*G)%(B**J*prod(Y)**d)==0
            assert ((2**(k+1)*N*B**2)**d*G)%prod(Y)**d==0
            hits+=G!=0
    print(f'{a}/{b}..{c}/{e}: rank {M.rows}, degree {J}, gcd 0 mod 1019, nonzero evaluations {hits}/2700')
