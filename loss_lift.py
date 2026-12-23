"""Erdos 850, loss case. Search 10**100 < m < 10**300 using the K coordinate."""
from collections import Counter
from functools import lru_cache
from math import gcd

H = 10**300

@lru_cache(None)
def primes(n):
    out = []
    k = 2
    while k*k <= n:
        if n%k == 0:
            out.append(k)
            while n%k == 0:
                n //= k
        k += 1
    if n > 1:
        out.append(n)
    return tuple(out)

def val(p,n):
    assert n>0
    e=0
    while n%p==0:
        n//=p
        e+=1
    return e

def tuples():
    for h in range(2,630,2):
        for i in range(1,50,2):
            t=h*i
            if 7**t>=H**2:
                break
            for j in range(1,25,2):
                if gcd(i,j)>1:
                    continue
                r=h*j
                for a in range(1,(t-1)//6+1,2):
                    if gcd(a,t)>1:
                        continue
                    lower=7**a*3**r
                    for b in range(1,630-r,2):
                        if lower*3**b>=H:
                            break
                        if gcd(b,r)>1:
                            continue
                        w=h*i*j+a*j+3*b*i
                        good=[l for l in primes(w) if l%(2*(h&-h))==1 and i*j%l]
                        if len(good)>=2:
                            yield h,i,j,a,b,w,good

def residues(h,i,j,b,w,l,left):
    # z = -epsilon*K - 1. P(z) = (1+z)^(w-B) - (1-z)^B.
    B=b*i
    s=val(l,w)
    g=val(l,B)
    d=s-g
    c=val(l,h)
    if d<=c:
        return
    W0=w//l**s
    B0=B//l**g
    # Unit root of P(l^d zeta)/l^(s+d) modulo l, derivative -W0.
    zeta=-W0*pow(B0,-1,l)%l
    inv=pow(W0,-1,l)
    q=l
    scale=l**(s+d)
    while q<=10**44:
        z=l**d*zeta
        mod=scale*q*l
        f=(pow(1+z,w-B,mod)-pow(1-z,B,mod))%mod
        assert f%(scale*q)==0
        zeta+=q*((f//(scale*q)*inv)%l)
        q*=l
    z=l**d*zeta
    assert (pow(1+z,w-B,scale*q)-pow(1-z,B,scale*q))%(scale*q)==0
    mod=q*l**d
    u=pow(1+z,-1,mod)
    target=(-u if left else (z-1)*u*u)%mod
    exponent=h*(i if left else j)
    # Each nonzero initial residue has at most one lift per digit after
    # removing the factor l^c in the derivative.
    for x in range(1,l):
        if pow(x,h,l)!=l-1:
            continue
        if (pow(x,exponent,l**(c+1))-target)%l**(c+1):
            continue
        inv=pow((exponent//l**c)*pow(x,exponent-1,l),-1,l)
        m=l
        while m*l**c<mod:
            step=m*l**c
            err=(target-pow(x,exponent,step*l))%(step*l)
            assert err%step==0
            x+=m*((err//step*inv)%l)
            m*=l
        assert pow(x,exponent,mod)==target
        yield x

def verify(t,r,a,b,u,left):
    v=b+r
    def difference(x):
        A,B=(u,x) if left else (x,u)
        delta=2*A**t-A**(2*a)*B**(2*v)-2*B**r+1
        return -delta if left else delta
    lo,hi=(3,1<<((H.bit_length()+v-1)//v)) if left else (7,1<<((2*H.bit_length()+t-1)//t))
    while lo<=hi:
        mid=(lo+hi)//2
        if difference(mid)>=0:
            hi=mid-1
        else:
            lo=mid+1
    if difference(lo)==0:
        raise AssertionError((t,r,a,b,u,left,lo))

def run():
    assert 3**630>H and 7**710>H**2
    hist=Counter()
    short=branches=small=checks=0
    for h,i,j,a,b,w,good in tuples():
        t,r=h*i,h*j
        M=max(t//2,b+r)
        left=M==t//2
        hist[len(good)]+=1
        assert 7<=M<630 and w<1200000 and len(good)<=4
        low=7 if left else 3
        if M<100:
            short+=1
            for l in good:
                for u in residues(h,i,j,b,w,l,left):
                    branches+=1
                    if u>=low and u%2 and u**M<H:
                        small+=1
                        verify(t,r,a,b,u,left)
        else:
            for u in range(low,1000,2):
                if u**M>=H:
                    break
                if sum(pow(u,h,l)==l-1 for l in good)>=2:
                    checks+=1
                    verify(t,r,a,b,u,left)
    print("tuples",sum(hist.values()),"by prime count",sorted(hist.items()))
    print("M<100",short,"lifted residues",branches,"in range",small)
    print("M>=100 root checks",checks,"equalities 0")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
