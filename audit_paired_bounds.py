"""Re-enumerate by T,R instead of h,i,j. Check bounds and both lift logs."""
from math import gcd
from pathlib import Path
from collections import Counter

def clog(n):
    k=0
    while 2**k<n:
        k+=1
    return k

def bound(t,a,v,r):
    d=t-a
    L=v
    while L*a<v*t:
        L+=v
    # Sum floors by the full period followed by the remaining a terms.
    N=t*(L+1)-((v-1)*(d-1)+gcd(v,d)-1)//2-(d-gcd(v,d))
    N-=sum((v*j+d-1)//d for j in range(d,t))
    D=d*(L+1)
    assert N-D>0 and (N-D)*36>=t*v
    k=0
    while (k+1)*(v*t-d*r)<=d*L:
        k+=1
    E=6+k*(2*clog(d)+6)+clog(k+1)+clog(N)
    P=(E*D)//(N-D)+1
    assert (P-1)*(N-D)<=E*D<P*(N-D)
    return max(d*(P+6*k+11+clog(N)+clog(k+2)),
               2+t*(2*clog(2*t)+P+clog(N))+3*L)

def enumerate_rows():
    for T in range(2,260,2):
        for R in range(2,260,2):
            h=gcd(T,R)
            i,j=T//h,R//h
            if (i*j)%2==0:
                continue
            for a in range(1,T//6+1):
                if T<=6*a or gcd(T,a)>1:
                    continue
                b=1
                while (T+a)*j+3*b*i<260:
                    W=(T+a)*j+3*b*i
                    if gcd(R,b)==1:
                        primes=[p for p in (5,13,17) if W%p==0 and
                                ((p-1)//gcd(p-1,h))%2==0 and (h*i*j*b)%p]
                        if len(primes)>=2:
                            yield W,h,i,j,a,b,bound(T//2,a,b+R,R//2)
                    b+=1

def initial(row):
    W,h,i,j,a,b,_=row
    R=h*j
    v=R+b
    beta=b*i
    assert max(7**(h*i//2),7**a*3**v)>3*W*5**32
    # Solve the two polynomials at precision 32 by exhaustive digit lifts.
    def lift(x,ok):
        assert ok(x,5)
        q=5
        for n in range(2,33):
            choices=[x+k*q for k in range(5) if ok(x+k*q,q*5)]
            assert len(choices)==1
            x=choices[0]
            q*=5
        return x
    def unit(u,q):
        z=5*u
        return pow(1+z,W-beta,25*q)==pow(1-z,beta,25*q)
    z=5*lift((-W//5*pow(beta,-1,5))%5,unit)
    B=lift(2,lambda B,q:(pow(B,R,q)*(1+z)**2+1-z)%q==0)
    assert min(B,5**32-B)**v>3*W*5**64

def read(name):
    return [tuple(map(int,s.split())) for s in Path(__file__).with_name(name).read_text().splitlines()]

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows=sorted(enumerate_rows())
    assert rows==read("paired_bounds.log")
    print("counts",sorted(Counter(x[0] for x in rows).items()))
    print("max H",max(x[-1] for x in rows))
    for row in rows:
        initial(row)
    print("precision 32 verified for all tuples")
    data=read("paired_lift.log")
    assert [x[:7] for x in data]==rows
    assert data==read("audit_paired_lift.log")
    for *_,cap,goal,count,check in data:
        assert 4*(goal-16)>=cap and goal>=64
        assert count==clog(goal)-5 and 0<=check<1000000007
    print("precision checks per implementation",sum(x[-2] for x in data))
    print("maximum precision",max(x[-3] for x in data))
    print("all rows agree")
