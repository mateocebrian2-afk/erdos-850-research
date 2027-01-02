"""Exact finite corroboration of three-generator packing and central-order cancellation."""
from math import gcd,lcm,isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factors(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0: n//=d
        d+=1
    if n>1: out.append(n)
    return out

def order(a,M,phi):
    o=phi
    assert pow(a,o,M)==1
    for p in factors(phi):
        while o%p==0 and pow(a,o//p,M)==1: o//=p
    return o

ps=[p for p in range(7,101) if prime(p)]
boxes=monomials=cancellations=extra_three=0
for C in ps:
    for m in range(1,4):
        M=C**m
        phi=(C-1)*C**(m-1)
        cs=[s for s in ps if s!=C]
        os={s:order(s,M,phi) for s in [2]+cs}
        powers={}
        for s in [2]+cs:
            xs=[];x=1
            while x**3<=M:
                xs.append(x);x*=s
            powers[s]=xs
        for i,s in enumerate(cs):
            for t in cs[i+1:]:
                L=lcm(os[s],os[t])
                o=os[2]
                K=lcm(L,o)
                seen=set()
                for x in powers[2]:
                    for y in powers[s]:
                        for z in powers[t]:
                            q=x*y*z
                            assert 0<q<M
                            seen.add(q%M)
                            monomials+=1
                assert len(seen)==len(powers[2])*len(powers[s])*len(powers[t])<=K
                boxes+=1
                if L%C==0: continue
                for n in range(7):
                    N=3**n
                    Delta=lcm(N,L)
                    J=Delta//N
                    v=lcm(o,N)
                    assert (v*J)%K==0
                    cancellations+=1
                    if n:
                        v1=lcm(o,N//3)
                        assert (3*v1*J)%K==0
                        extra_three+=1
assert 10**90*262**7<10**108
assert 10**89*257**7<10**106
assert 8*10**76*257**6<3**192
print(f'{boxes=}, {monomials=}, {cancellations=}, {extra_three=}')
print('Exact three-generator audit passed.')
