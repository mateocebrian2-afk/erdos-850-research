"""Independent exact finite audits; not a substitute for the written proof."""
from math import gcd,lcm,isqrt

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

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

def order(a,m,phi):
    o=phi
    assert pow(a,o,m)==1
    for p in factors(phi):
        while o%p==0 and pow(a,o//p,m)==1: o//=p
    return o

rectangles=monomials=lifts=resultants=0
ps=[p for p in range(7,201) if prime(p)]
rs=[r for r in range(17,200000) if prime(r)][::71]
for r in rs:
    cs=[p for p in ps if 2*p<r]
    os={p:order(p,r,r-1) for p in cs}
    powers={}
    for p in cs:
        xs=[]; x=1
        while x**3<=r:
            xs.append(x);x*=p
        powers[p]=xs
    for i,s in enumerate(cs):
        for t in cs[i+1:]:
            a,b=os[s],os[t]
            N=lcm(a//gcd(a,2),b//gcd(b,2))
            seen=set()
            for x in powers[s]:
                for y in powers[t]:
                    z=x*y
                    assert 0<2*z<r
                    z%=r
                    seen.add(min(z,r-z))
                    monomials+=1
            assert len(seen)==len(powers[s])*len(powers[t])<=N
            rectangles+=1

for i,s in enumerate(ps):
    a=order(2,s,s-1)
    for t in ps[i+1:]:
        b=order(2,t,t-1)
        for M in range(1,5):
            B=order(2,t**M,t**(M-1)*(t-1))
            assert gcd(a,B)==gcd(a,b)
            lifts+=1

for r in range(3,72,2):
    for v in range(2,21,2):
        for a in range(1,20,2):
            E=abs(v+1-a)
            if not E: continue
            P=2**(v+1)*r**a-1
            Q=2*r-1
            assert (2**E-1)%gcd(P,Q)==0
            resultants+=1

print(f'{rectangles=}, {monomials=}, {lifts=}, {resultants=}')
print('Exact finite audit passed.')
