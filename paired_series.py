"""Finite controls for the expansion and denominator estimates in Section 3."""
from math import factorial,prod
from paired_bounds import rows

if not __debug__:
    raise RuntimeError("Enable assertions")

def coefficients(t,a,K):
    d=t-a
    for j in range(t+1):
        scaled=[1]
        for k in range(1,K+1):
            # c[j,k] times d^(2k), computed before any cancellation.
            num=j*d**k*prod(j-a*k-s*d for s in range(1,k))
            value,rem=divmod(num,factorial(k))
            assert rem==0 and abs(value)<=2**(3*k+1)*d**(2*k)
            scaled.append(value)
        yield scaled

cases=count=0
for W,h,i,j,a,b,H in rows():
    t=h*i//2
    r=h*j//2
    v=b+2*r
    d=t-a
    L=v*((t+a-1)//a)
    K=L*d//(t*v-r*d)
    c=list(coefficients(t,a,K))
    assert c[0]==[1]+[0]*K
    for k in range(K+1):
        assert c[t][k]-c[a][k]==(d*d if k==1 else 0)
        for s in range(2,t+1):
            assert c[s][k]==sum(c[1][l]*c[s-1][k-l] for l in range(k+1))
        count+=t+1
    cases+=1
print("tuples",cases,"scaled coefficients including constant terms",count)
print("denominators, coefficient bounds, products and defining equation verified")
