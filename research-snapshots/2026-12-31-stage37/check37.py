"""Exact small-degree sanity checks, NOT a proof of the uniform statements."""
from fractions import Fraction as F
from math import comb, factorial
from functools import reduce
from itertools import product

def gb(a,k):
    b=F(1)
    for i in range(k):
        b*= (a-i)/(i+1)
    return b

def isprime(p):
    return p>=2 and all(p%d for d in range(2,int(p**.5)+1))
def vp(n,p):
    v=0
    while n%p==0 and n: n//=p; v+=1
    return v
def pair(n):
    A=[(-1)**k*gb(F(n)+F(1,3),k)*comb(2*n-k,n) for k in range(n+1)]
    B=[(-1)**k*gb(F(n)-F(1,3),k)*comb(2*n-k,n) for k in range(n+1)]
    return A,B
def ev(P,z): return sum(a*z**k for k,a in enumerate(P))
def mod(a,M): return (a.numerator*pow(a.denominator,-1,M))%M
z=F(128,125)
previous=None
series=[(-1)**j*gb(F(1,3),j) for j in range(261)]
for n in range(1,131):
    A,B=pair(n)
    for j in range(2*n+1):
        assert sum(B[k]*series[j-k] for k in range(min(n,j)+1))==(A[j] if j<=n else 0)
    if n<4: continue
    D=3**(n+vp(factorial(n),3))
    G=1
    for p in range(5,3*n//2+1):
        if isprime(p) and (n<p or (n<2*p and 5*p<=3*n)): G*=p
    for a in A+B:
        assert (a*D/G).denominator==1,(n,a,D,G)
    P=5*D*125**n*ev(A,z)/G
    Q=D*125**n*ev(B,z)/G
    assert P.denominator==Q.denominator==1
    assert abs(ev(A,z)*125**n)<=128**n*(n+1)
    assert abs(ev(B,z)*125**n)<=128**n*(n+1)
    M=2**(14*n+7)
    R=5*sum(series[j]*z**j for j in range(2*n+1))
    assert mod(R**3+3,M)==0
    assert mod(P-R*Q,M)==0
    if previous:
        P0,Q0=previous
        assert P0*Q!=P*Q0
    previous=P,Q
print("Exact coefficient, gcd, determinant, height and modular checks passed (degrees 1–130).")
