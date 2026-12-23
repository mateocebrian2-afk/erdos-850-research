"""Height test for the loss equation. All calculations use integers."""
from math import gcd
from functools import lru_cache
H=10**100

@lru_cache(None)
def factors(n):
    out=[]
    k=2
    while k*k<=n:
        if n%k==0:
            out.append(k)
            while n%k==0:n//=k
        k+=1
    if n>1:out.append(n)
    return out

def shapes():
    for h in range(2,210,2):
        for i in range(1,119,2):
            t=h*i
            if 7**t>=H**2: break
            for j in range(1,105,2):
                if gcd(i,j)>1:continue
                for a in range(1,t//6+1,2):
                    if 6*a>=t or gcd(a,t)>1:continue
                    for b in range(1,210-h*j,2):
                        v=b+h*j
                        if 7**a*3**v>=H:break
                        if gcd(b,h*j)>1:continue
                        W=h*i*j+a*j+3*b*i
                        good=[l for l in factors(W) if l%(2*(h&-h))==1 and gcd(l,i*j)==1]
                        if len(good)<2:continue
                        yield h,i,j,a,b,good

def possible(u,h,good):
    return sum(pow(u,h,l)==l-1 for l in good)>=2

def first_true(lo,hi,predicate):
    # Return the first true input in [lo,hi], or hi+1.
    while lo<=hi:
        mid=(lo+hi)//2
        if predicate(mid):
            hi=mid-1
        else:
            lo=mid+1
    return lo

def test():
    assert 3**210>H and 7**238>H**2
    count=trials=lift=0
    least=1000
    for h,i,j,a,b,good in shapes():
        count+=1
        t=h*i
        r=h*j
        v=b+r
        least=min(least,max(t//2,v))
        if t//2>=v:
            A=7
            while A**(t//2)<H:
                trials+=1
                if possible(A,h,good):
                    lift+=1
                    def f(B):
                        return A**(2*a)*B**(2*v)+2*B**r-1-2*A**t
                    B=first_true(3,1<<((H.bit_length()+v-1)//v),lambda z:f(z)>=0)
                    if f(B)==0:
                        raise AssertionError((A,B,h,i,j,a,b))
                A+=2
        else:
            B=3
            while B**v<H:
                trials+=1
                if possible(B,h,good):
                    lift+=1
                    def f(A):
                        return 2*A**t-A**(2*a)*B**(2*v)-2*B**r+1
                    A=first_true(7,1<<((2*H.bit_length()+t-1)//t),lambda z:f(z)>=0)
                    if f(A)==0:
                        raise AssertionError((A,B,h,i,j,a,b))
                B+=2
    print("height",H)
    print("exponent tuples",count,"minimum max(t/2,v)",least)
    print("odd base trials",trials,"root checks",lift,"equalities 0")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test()
