"""Recount via the two reduced exponents and the adjacent square roots."""
from math import gcd,isqrt
from functools import lru_cache
from sympy import factorint,integer_nthroot

H=10**100

@lru_cache(None)
def primes(w):
    return tuple(map(int,factorint(w)))

def tuples():
    T=2
    while 7**T<H*H:
        R=2
        while 3**R<H:
            h=gcd(T,R)
            i,j=T//h,R//h
            if i*j%2:
                for a in range(1,(T-1)//6+1):
                    if gcd(T,a)>1:
                        continue
                    v=R+1
                    while 7**a*3**v<H:
                        b=v-R
                        if gcd(R,b)==1:
                            w=(T*R+a*R+3*b*T)//h
                            allowed=[p for p in primes(w) if p>2 and (p-1)//gcd(p-1,h)%2==0 and i*j%p]
                            if len(allowed)>=2:
                                yield T,R,h,a,v,allowed
                        v+=1
            R+=2
        T+=2

def audit():
    count=trials=roots=0
    least=H
    for T,R,h,a,v,allowed in tuples():
        count+=1
        e=max(T//2,v)
        least=min(e,least)
        known_a=T//2>=v
        top=int(integer_nthroot(H-1,e)[0])
        s=T//2-a
        for u in range(7 if known_a else 3,top+1,2):
            trials+=1
            if sum((u**h+1)%p==0 for p in allowed)<2:
                continue
            roots+=1
            if known_a:
                A=u
                B,exact=integer_nthroot(isqrt(2*A**(2*s)),v)
                B=int(B)
            else:
                B=u
                A,exact=integer_nthroot(isqrt(B**(2*v)//2)+1,s)
                A=int(A)
            if exact and (2*A**(2*s)-B**(2*v))*A**(2*a)==2*B**R-1:
                raise AssertionError((A,B,T,R,a,v))
    print("height",H)
    print("exponent tuples",count,"minimum max(t/2,v)",least)
    print("odd base trials",trials,"root checks",roots,"equalities 0")

if __name__=="__main__":
    audit()
