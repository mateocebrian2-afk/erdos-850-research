"""Exact rectangular Padé coefficient/evaluation diagnostics, not uniform bounds."""
from math import comb,gcd,log2
from fractions import Fraction
from itertools import product

def denominator(m,N):
    x=N;v=0
    while x:
        x//=m;v+=x
    return m**(N+v)

def shifted(m,a,b,sign,D):
    # A has degree a, B has degree b. For A use sign=+1.
    N=a+b;x=Fraction(D);C=[]
    for k in range(a+1):
        y=x*comb(N-k,b)
        assert y.denominator==1,(m,a,b,k)
        C.append(y.numerator)
        x*=Fraction(m*(b-k)+sign,m*(k+1))
    return C

def homo(C,R,S,N):
    v=0;sp=1
    for c in C[::-1]:
        v=v*R+c*sp
        sp*=S
    return v*S**(N-(len(C)-1))

def eval_pair(m,a,b,aa,bb,z):
    N=max(a,b);D=denominator(m,N)
    S=aa**m;T=z*bb**m;R=T-S
    v=(abs(R)&-abs(R)).bit_length()-1
    A=shifted(m,a,b,1,D);B=shifted(m,b,a,-1,D)
    P=aa*homo(A,R,S,N);Q=bb*homo(B,R,S,N)
    g=gcd(P,Q);g2=(g&-g).bit_length()-1;go=g>>g2
    return log2(max(abs(P),abs(Q))//go)/(v*(a+b+1)),log2(go)/(a+b),log2(gcd(*A,*B))/(a+b)

if __name__=='__main__':
    anchors=[(5,449,357,-3),(5,1,1,9),(7,1,1,-9),(7,1,1,9),(7,1,1,-3),(7,39,107,-3)]
    for m,aa,bb,z in anchors:
        print(f"exponent={m}, anchor={aa}/{bb}, target={z}",flush=True)
        for N in (100,300,1000):
            rows=[]
            for ratio in (0.25,0.4,0.5,0.6,0.75,0.8,0.9,0.95,0.975,0.99,1):
                M=max(1,int(N*ratio))
                for a,b in {(N,M),(M,N)}:
                    rank=eval_pair(m,a,b,aa,bb,z)
                    rows.append((rank,a,b))
            rows.sort()
            print(N, "best", rows[:4], "equal", next(x for x in rows if x[1]==x[2]),flush=True)
