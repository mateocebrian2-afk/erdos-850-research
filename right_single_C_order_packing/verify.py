"""Exact finite corroboration of the auxiliary order and full packing inequalities."""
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
        while o%p==0 and pow(a,o//p,M)==1:
            o//=p
    return o

ps=[p for p in range(7,101) if prime(p)]
rectangles=monomials=aux_orders=three_free=excluded_kernel=0
for C in ps:
    for m in range(1,4):
        M=C**m
        phi=(C-1)*C**(m-1)
        cs=[s for s in ps if s!=C]
        os={s:order(s,M,phi) for s in cs}
        pw={}
        for s in cs:
            xs=[];x=1
            while x**3<=M:
                xs.append(x);x*=s
            pw[s]=xs
        for i,s in enumerate(cs):
            for t in cs[i+1:]:
                L=lcm(os[s],os[t])
                seen=set()
                for x in pw[s]:
                    for y in pw[t]:
                        z=x*y
                        assert 0<z<M
                        seen.add(z%M)
                        monomials+=1
                assert len(seen)==len(pw[s])*len(pw[t])<=L
                rectangles+=1
                if L%C==0:
                    excluded_kernel+=1
                    continue
                assert (C-1)%L==0
                for n in range(7):
                    N=3**n
                    Delta=lcm(N,L)
                    J=Delta//N
                    D=gcd(N,C-1)
                    DL=gcd(N,L)
                    assert J*DL%L==0 and DL<=D
                    aux_orders+=1
                    if C%3==2:
                        assert D==DL==1 and J%L==0
                        three_free+=1

assert 10**64*185**5<10**76
assert 2*10**51*151**4<10**62
assert 8*10**51*185**4<3**128
print(f'{rectangles=}, {monomials=}, {aux_orders=}, {three_free=}, {excluded_kernel=}')
print('Exact auxiliary packing audit passed.')
