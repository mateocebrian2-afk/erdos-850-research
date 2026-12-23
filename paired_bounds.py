"""Generate all surviving W<260 exponent tuples and their Runge bounds."""
from math import gcd

def bits(n):
    return (n-1).bit_length()

def bound(t,a,v,r):
    d=t-a
    L=v*((t+a-1)//a)
    N=sum(L+1-(v*j+d-1)//d for j in range(t))
    D=d*(L+1)
    assert N>D>0
    K=L*d//(t*v-r*d)
    E=6+2*K*bits(d)+6*K+bits(K+1)+bits(N)
    P=1+D*E//(N-D)
    tail=d*(P+6*(K+1)+5+bits(N)+bits(K+2))
    resultant=2+2*t*bits(2*t)+3*L+t*(P+bits(N))
    return max(tail,resultant)

def rows():
    for W in (130,170):
        for h in range(2,W,2):
            for i in range(1,W//h+1,2):
                T=h*i
                for j in range(1,W//T+1,2):
                    R=h*j
                    if gcd(i,j)>1:
                        continue
                    for a in range(1,(T-1)//6+1,2):
                        if gcd(a,T)>1:
                            continue
                        b,rest=divmod(W-(T+a)*j,3*i)
                        if rest or b<=0 or gcd(b,R)>1:
                            continue
                        if h%4!=2 or gcd(h*i*j*b,W//2)>1:
                            continue
                        yield W,h,i,j,a,b,bound(T//2,a,b+R,R//2)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for row in rows():
        print(*row)
