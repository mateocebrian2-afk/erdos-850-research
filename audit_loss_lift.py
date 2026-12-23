"""Alternative loss search using the smaller center and integer roots."""
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt
from sympy import factorint,integer_nthroot

H=10**300

@lru_cache(None)
def prime_list(w):
    return tuple(map(int,factorint(w)))

def separate(n,p):
    q=1
    while n%p==0:
        q*=p
        n//=p
    return q,n

def tuples():
    T=2
    while 7**T<H*H:
        R=2
        while 3**R<H:
            h=gcd(T,R)
            i,j=T//h,R//h
            if i*j%2 and 12*i<600 and 12*j<300:
                for a in range(1,(T-1)//6+1):
                    if gcd(T,a)>1:
                        continue
                    v=R+1
                    size=7**a*3**v
                    while size<H:
                        b=v-R
                        if gcd(R,b)==1:
                            W=(T*R+a*R+3*b*T)//h
                            good=[p for p in prime_list(W) if p>2 and (p-1)//gcd(p-1,h)%2==0 and i*j%p]
                            if len(good)>=2:
                                yield T,R,h,a,v,W,good
                        size*=3
                        v+=1
            R+=2
        T+=2

def recover(T,R,h,b,W,p,left):
    # y=(epsilon*m-1)/2. Solve (1+y)^J (1+2*y)^B = 1.
    B=b*(T//h)
    J=W-2*B
    S,w=separate(W,p)
    G,beta=separate(B,p)
    exp=T if left else R
    C,E=separate(exp,p)
    if S<=G*C:
        return
    D=S//G
    stop=p
    while stop<=10**44:
        stop*=p
    root=w*pow(beta,-1,p)%p
    q=p
    while q<stop:
        q=min(q*q,stop)
        mod=q*S*D
        u=1+D*root
        v=2*u-1
        F=(pow(u,J,mod)*pow(v,B,mod)-1)%mod
        Fp=pow(u,J-1,mod)*pow(v,B-1,mod)*(J*v+2*B*u)%mod
        assert F%(S*D)==Fp%S==0
        root=(root-F//(S*D)*pow(Fp//S,-1,q))%q
    mod=D*stop
    u=1+D*root
    v=2*u-1
    assert (pow(u,J,S*mod)*pow(v,B,S*mod))%(S*mod)==1
    # Solve the principal-unit equation by multiplicative Newton steps.
    target=(u if left else u*v)%mod
    if (target-1)%(p*C):
        return
    unit=1
    q=p
    while q<mod//C:
        q=min(q*q,mod//C)
        err=(target*pow(unit,-exp,q*C)-1)%(q*C)
        assert err%C==0
        unit=unit*(1+err//C*pow(E,-1,q))%q
    assert pow(unit,exp,mod)==target
    for a0 in range(1,p):
        if pow(a0,h,p)==p-1:
            unity=pow(a0,mod//p,mod)
            u0=unity*unit%(mod//C)
            assert pow(u0,exp,mod)==(-target)%mod
            yield u0

def check(T,R,a,v,u,left):
    s=T//2-a
    if left:
        A=u
        B,exact=integer_nthroot(isqrt(2*A**(2*s)),v)
        B=int(B)
    else:
        B=u
        A,exact=integer_nthroot(isqrt(B**(2*v)//2)+1,s)
        A=int(A)
    if exact and (2*A**(2*s)-B**(2*v))*A**(2*a)==2*B**R-1:
        raise AssertionError((A,B,T,R,a,v))

@lru_cache(None)
def top(M):
    return int(integer_nthroot(H-1,M)[0])

def audit():
    hist=Counter()
    short=branches=small=checks=0
    for T,R,h,a,v,W,good in tuples():
        M=max(T//2,v)
        left=T//2>=v
        low=7 if left else 3
        hist[len(good)]+=1
        assert len(good)<=4 and W<1200000 and 7<=M<630
        if M<100:
            short+=1
            for p in good:
                for u in recover(T,R,h,v-R,W,p,left):
                    branches+=1
                    if u%2 and low<=u<=top(M):
                        small+=1
                        check(T,R,a,v,u,left)
        else:
            for u in range(low,top(M)+1,2):
                if sum((u**h+1)%p==0 for p in good)>=2:
                    checks+=1
                    check(T,R,a,v,u,left)
    print("tuples",sum(hist.values()),"by prime count",sorted(hist.items()))
    print("M<100",short,"lifted residues",branches,"in range",small)
    print("M>=100 root checks",checks,"equalities 0")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    audit()
