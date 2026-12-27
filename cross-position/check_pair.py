"""Finite audit of the pair identities. Python 3 only, run without -O.
Does not rely on an example of a full matching triple.
"""
from fractions import Fraction as Q
from math import gcd
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Enable assertions")

def rad(N):
    r=list(range(N+1))
    R=[1]*(N+1)
    for p in range(2,N+1):
        if r[p]==p:
            for a in range(p,N+1,p):
                r[a]=0
                R[a]*=p
    return R

def loc(X,Y):
    g=gcd(X,Y)
    c=g//gcd(g,Y//g)
    F=Y//gcd(X*X,Y)
    a=X//g
    assert Y*c==F*g*g and c*a*a*Y==F*X*X
    assert gcd(F,c*a)==1
    return g,c,F,a

def audit(N,M,i,j,R):
    x,y=N+i,M+i
    z,w=N+j,M+j
    gi,ci,Fi,ai=loc(x,y)
    gj,cj,Fj,aj=loc(z,w)
    assert ci%R[ai]==0 and cj%R[aj]==0
    Z=Fi*Fj
    D=M-N
    A=Fj*ci*ai**2
    B=Fi*cj*aj**2
    assert A*y==Z*x*x and B*w==Z*z*z
    assert (B-A)*y*w==(j-i)*Z*(y*w-D*D)
    assert 0<B-A<(j-i)*Z
    assert gcd(A,B)<=2
    assert gi*gj<=2*D
    assert ci*cj*y*w==Z*(gi*gj)**2 and ci*cj<4*Z
    assert (B-A)*M < 8*N*Z
    assert M<8*N*Z
    assert (B-A)*N<24*A
    assert A>0 and (B-A)*M<192*Z*A
    assert Q(A,B)==Q(Fj*ci,Fi*cj)*Q(ai,aj)**2

def local():
    cnt=0
    for r in range(1,111):
        for s in range(1,111):
            g,c,F,a=loc(2**r,2**s)
            g,c,F,a=(x.bit_length()-1 for x in (g,c,F,a))
            assert c==min(r,s)-min(min(r,s),max(0,s-r))
            assert 2*r-s==c+2*a-F
            for K in (Q(1),Q(2),Q(5,2),Q(25,8),Q(10),Q(67,3)):
                assert a<=(K-1)*c+max(r-K*s,0)
                cnt+=1
    print('Local exponent tests',cnt)

def checkpairs(B):
    R=rad(B+1)
    count=0
    for i,j in [(-1,0),(0,1),(-1,1)]:
        seen=defaultdict(list)
        for M in range(3,B+1):
            t=R[M+i],R[M+j]
            for N in seen[t]:
                audit(N,M,i,j,R)
                count+=1
            seen[t].append(M)
    print('Matched pairs checked',count,'center limit',B)

local()
checkpairs(300000)
