"""Exact checks for the height and common exponent arguments. Standard Python 3."""
from fractions import Fraction as F
from math import gcd, prod

def check(ok):
    if not ok:
        raise ArithmeticError("check failed")

def constants():
    check(2**2*3**2*5*7 == 4*315 and 315 > 2**8)
    check(4*17**3 <= 5*16**3 and (17**8 < 2*16**8))
    check(max(9**2, 5**2, 2*9*5+4) <= 96)
    check((30**6*96**15)**4*16**44 < 2**(37*11)*90**44)
    cost=F(6,11)+F(47,1100)+F(37,3200)+F(1,6400)
    check(cost<F(3,5))
    check(F(2,5)-F(6,100)==F(34,100))
    check(8*800<2**26)
    check(1000**2*99<100*(1000-2)**2)
    print("height cost",cost,"< 3/5")

def height_examples():
    total=0
    for b in range(2,18):
        for a in range(1,b):
            if gcd(a,b)>1: continue
            for g in (4,6,10,12,15,30):
                n,m=g*a*a,g*b*b
                for ti,tj in ((1,2),(-2,-1)):
                    X,Y=n+ti,m+ti
                    X1,Y1=n+tj,m+tj
                    Z=(Y//gcd(Y,X**2))*(Y1//gcd(Y1,X1**2))
                    W=F(Z*(m-n)**2,Y*Y1)
                    check(W.denominator==1)
                    M=m-1 if ti<0 else m+1
                    for u in (b-a,b+a):
                        T=g*u*u
                        U,V=F(Y,T),F(Y1,T)
                        check((1+W/Z*U*V-4*(tj*U-ti*V))**2==4*W/Z*U*V)
                        check(gcd(Y,T)*gcd(Y1,T)*W>=u*u)
                        if M>1000:
                            check(max(U.numerator,U.denominator)*max(V.numerator,V.denominator)<=5*g*M*Z)
                        total+=1
    print("synthetic normalized coordinates",total)

def primes(g):
    return [p for p in range(2,g+1) if g%p==0 and all(p%d for d in range(2,p))]

def powers(p):
    z=p
    while z<2**80:
        yield z
        z*=p

def sieve(L,K):
    # For L=47 use B-A. For L=97 use B^2-A^2.
    j=1 if L==47 else 2
    R=K*(2 if j==1 else 1)*L
    check(100*j-2*L==6)
    check(30**199 * 99**100 > 2*R**100)
    check(6**199 * 99**100 * 2**480 > 2*R**100)
    tested=screened=centers=survived=0
    for g in range(6,30):
        if len(primes(g))<2: continue
        p,q=primes(g)
        for a in powers(p):
            for b in powers(q):
                A,B=sorted((a,b))
                tested+=1
                H=99*g*g*(B**j-A**j)
                V=B**(2*L)
                # First replace the squared relative difference by 1.
                if H**100>=2*g*V*K**100: continue
                U=A**(2*L)
                if (H*V**2)**100>=2*g*V*(K*(V-U)**2)**100: continue
                screened+=1
                print("possible before exact Z",L,g,A,B)
                for ell in range(3,L+1,2):
                    n,m=g*A**(2*ell),g*B**(2*ell)
                    for k in (-1,1):
                        centers+=1
                        Z=prod((m+h-k)//gcd(m+h-k,(n+h-k)**2)
                               for h in (-1,0,1) if h!=k)
                        if Z**100<=m-k:
                            survived+=1
    print("L",L,"pairs",tested,"retained",screened,"orientations tested",centers,"surviving",survived)
    check(survived==0)

if __name__=="__main__":
    constants()
    height_examples()
    sieve(47,800)
    sieve(97,400)
