"""Exact arithmetic audits of the deep-unit transfers and signed reconstruction."""
from fractions import Fraction
from random import Random

def vp(n,p):
    assert n
    e=0
    while n%p==0:n//=p;e+=1
    return e

def smooth23(n):
    if n<=0:return None
    a,b=vp(n,2),vp(n,3)
    return (a,b) if n==2**a*3**b else None

def audit():
    assert Fraction(361,10)*Fraction(3,2)**4 < 200
    assert 200*12**2==28800 and 4*28800<120000
    assert 8**30>4*10**12*3**30
    assert 8**5>70*3**5
    assert 8**3>15*3**3
    assert [pow(3,n,16) for n in range(4)]==[1,3,9,11]
    assert [pow(3,n,5) for n in range(4)]==[1,3,4,2]
    assert [pow(2,n,5) for n in range(4)]==[1,2,4,3]
    rng=Random(287)
    count=0
    deep=0
    for _ in range(2000):
        m,n=rng.randrange(3,16),rng.randrange(1,11)
        L=2**m*3**n
        x,y=[rng.choice([-1,1])*rng.randrange(1,30) for i in range(2)]
        a,b=[rng.randrange(1,8) for i in range(2)]
        P=1+L*x;Q=1+L*y
        W=1-P**a*Q**b
        assert W%L==0
        assert (W//L+a*x+b*y)%L==0
        assert vp(P*P-1,2)>=m+1 and vp(Q*Q-1,2)>=m+1
        assert vp(P*P-1,3)>=n and vp(Q*Q-1,3)>=n
        count+=1
        # The valuation identity uses the square of a genuine smooth half.
        Y=2**m*3**n
        assert (Y-1)**2-1==Y*(Y-2)
        assert vp((Y-1)**2-1,2)==m+1 and vp((Y-1)**2-1,3)==n
        deep+=1
    for h in range(3,1000):
        # z=3*2^h is the only possible 3-smooth input with v3(z)=1.
        # 1+2^(h+1) cannot be a power of 3: mod16 forces exponent 0
        # mod4, while mod5 forbids that.
        N=1+2**(h+1)
        assert N%16==1 and N%5!=1
    square=0;cube=0;synthetic=0
    for L0 in range(24,2401,24):
        for x in range(1,30):
            z=L0*x
            assert 1-(1+z)*(1-z)==z*z
            assert 1-(1-2*z)*(1+z)**2==z*z*(3+2*z)
            assert smooth23(z*z*(3+2*z)) is None
            square+=1;cube+=1
        for x in range(1,15):
            for y in range(1,15):
                W=(L0*x+1)*(L0*y-1)+1
                assert W//L0==L0*x*y+y-x
                s=smooth23(W)
                if s and s[1]%2:
                    # For a genuine smooth W with odd 3-valuation, exact
                    # first-order cancellation must not occur.
                    assert x!=y
                    for p,q,p_exp,q_exp in [(2,3,s[0],s[1]),(3,2,s[1],s[0])]:
                        M0=p**min(vp(L0,p),vp(W//L0,p))
                        assert (y-x)%M0==0
                        assert abs(y-x)>=M0
                    synthetic+=1
    print("EXACT AUDITS",count,"signed congruences",deep,"deep valuations",
          square,"square identities",cube,"cubic exclusions",
          synthetic,"smooth odd-3 synthetic cases; 997 modular cases",flush=True)
if __name__=="__main__":audit()
