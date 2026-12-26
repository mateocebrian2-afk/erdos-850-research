"""Exact checks for RISE_PRODUCT.md. Python 3 and SymPy, assertions enabled."""
from fractions import Fraction as Q
from math import gcd, prod
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")


def arithmetic():
    # The identities extend to nonmatches. Skip the two exceptional equations
    # precisely where their nonvanishing is used.
    branches = [0,0,0]
    exceptions = 0
    nontrivial = [0,0]
    max_n = 181
    for N in range(3, max_n):
        X = (N-1,N,N+1)
        T = prod(X)
        gaps = set(range(1,501)) | {T, 2*T, T//2, 3*T, T//3}
        for gap in sorted(gaps):
            M = N+gap
            Y = (M-1,M,M+1)
            g = [gcd(gap,x) for x in X]
            a = [x//z for x,z in zip(X,g)]
            b = [y//z for y,z in zip(Y,g)]
            u = [gcd(z,k) for z,k in zip(g,b)]
            A, G, C = prod(a), prod(g), prod(g)//prod(u)
            U, v = u[0]*u[2], u[1]
            t, rem = divmod(2*gap,G)
            assert not rem and C*U*v==G and A*G==T
            assert gcd(u[0],u[2]) == gcd(U,v) == 1
            assert 2*(A+t) % U == (2*A-t) % v == 0
            E = (2*A-t)**2 - 9*t*t*N*N
            assert E % (U*v*v) == 0
            F = prod(y//gcd(x*x,y) for x,y in zip(X,Y))
            assert F*G**2 == prod(Y)*C and 4*F > M*C*t*t
            if (2*A-t)*E==0:
                assert M==N**3
                exceptions += 1
                continue
            nontrivial[0] += U>1
            nontrivial[1] += v>1
            if A<=t:
                branches[0] += 1
                assert M<=7*C*t**3
            elif A<=t*N:
                branches[1] += 1
                assert U*v*v<=9*t*t*N*N
                assert M**4<=36864*C**6*t**10*A**5
            else:
                branches[2] += 1
                assert M**4<=A**8
            for p,q in ((1,1),(2,1),(5,2),(3,1),(4,1),(20,1)):
                # delta = D_K^q for K=p/q, so all quantities are integers.
                delta = prod(x**q//gcd(x**q,y**p) for x,y in zip(X,Y))
                m = max(5*p+q,8*(p-q))
                assert A**q <= delta*C**(p-q)
                assert M**(4*q) <= 36864**q * delta**8 * (C*t*t)**m
                assert (24*F)**m * delta**8 > M**(m+4*q)
    assert min(branches)>0 and min(nontrivial)>0 and exceptions>0
    print("Gap cases:",branches,"skipped cubic centers:",exceptions)
    print("Nontrivial U and v counts:",nontrivial)


def algebra():
    assert 4**6 * 3**2 == 36864 < 6**6
    assert 7**4 < 36864
    for K in (Q(1), Q(3), Q(40)):
        m = max(5*K+1,8*(K-1))
        assert m >= 5*K+1 and m >= 6 and 2*m >= 12 and 8*(K-1) <= m
    w,z,b = sp.symbols("w z b",positive=True)
    lam, L = (1+w)/2, w*w*z
    assert sp.cancel(z*(1-lam)+(L-z)/(4*lam))==0
    assert sp.expand((1-lam)+w*(1-b)-(b-lam*b*b)-lam*(b-1)**2)==0
    assert sp.cancel(1/(4*lam)-(b-lam*b*b)-lam*(b-1/(2*lam))**2)==0
    assert sp.expand(3-lam-1-(3-w)/2)==0
    assert sp.expand(L-w*w*z)==0
    print("Branch exponents, constants and both quadratic bounds passed.")


if __name__=="__main__":
    algebra()
    arithmetic()
