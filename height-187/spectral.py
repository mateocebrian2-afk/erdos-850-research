"""Arithmetic only for rows 3 and 4 in Proposition 4 of Hexagon 2612.04228v2.
No verification of the spectral input is claimed. Python 3.10+ standard library.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import gcd, lcm

S = 10**23
def unit_log(x):
    # For 1 <= x <= 2 the omitted series tail is below 1/S.
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    v = (S*t).__floor__()
    tot = 0
    for j in range(1,52,2):
        tot += (2*v)//j
        v = (v*t*t).__floor__()
    # Each scaled power undershoots by <2, each summand by <5.
    return Q(tot, S), Q(tot+131,S)

L2,U2 = unit_log(Q(2))
assert Q(2*S,53*3**53)*Q(9,8)<1
@lru_cache(None)
def log_bounds(x):
    x=Q(x)
    assert x>0
    if x < 1:
        a,b = log_bounds(1/x)
        return -b,-a
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:
        k-=1
    a,b = unit_log(x/2**k)
    return a+k*L2,b+k*U2

def ln(x,sgn=1):
    return log_bounds(x)[int(sgn>0)]

def F(x,sgn):
    return x*ln(x,sgn) if x else Q(0)

def pol(k,i):
    a=[Q(1)]
    for j in range(i):
        a.append(a[-1]*Q((i-j)*(12*(i-j)-k),(j+1)*(12*(j+1)+k)))
    d=lcm(*(x.denominator for x in a))
    p=[int(d*x) for x in a]
    assert gcd(*p)==1
    return p

def prime_powers(n):
    for p in range(2,n+1):
        if any(p%d==0 for d in range(2,p)):
            continue
        q=p
        while q<=n:
            yield q,p
            q*=p

def compute(N=50,D=25,w=Q(9,10),b=72):
    a,r=6-w,6+w
    m=1/a-1/r
    H=ln(36/(a*r),-1)+(a-1)*m-2*U2
    Hup=ln(36/(a*r))+(a-1)*m-2*L2
    d=m/12
    V=5*m/6
    L=(ln(36/(a*r))+a*m)/6
    eps=Q(1,2**b)
    A=Q(0)
    cols={1:[],5:[]}
    for k,n in [(1,N),(5,D)]:
        for i in range(n+1):
            u,v=Q(12*i+k),Q(12*i+12-k)
            H+=ln((u+v)**2/(4*u*v),-1)
            Hup+=ln((u+v)**2/(4*u*v))
            mass=1/u-1/v
            d+=u*mass/12
            if (k,i)==(1,0):
                mass+=m
                cols[k].extend([(1/a,1/u,1,i),(1/r,1/a,2,i),(1/v,1/r,1,i)])
            else:
                cols[k].append((1/v,1/u,1,i))
            P=pol(k,i)
            assert b%6==0
            A+=mass*ln((P[-1]+eps*sum(P))**2+Q(1,2**(b//6))*(P[0]+eps*sum(P))**2)/2
    H=H/12 # Lower bound.
    G=Hup/12+d
    assert G<1 and G>=2*m
    # Section 17.
    assert sum(Q(1,j) for j in range(1,10001))-ln(10001)+ln(Q(628318,100000),-1)>Q(2415,1000)
    phi=Q(0)
    for col in cols.values():
        col.sort()
        for idx,(l,r,t,i) in enumerate(col):
            phi+=Q(t*t,4)*(F(r,1)-F(l,-1)-F(r-l,-1)-Q(2415,1000)*(r-l))
            for u,v,s,j in col[idx+1:]:
                assert u>=r
                e=1 if i!=j else -1
                phi+=Q(t*s*e,4)*(F(v-l,e)-F(u-l,-e)-F(v-r,-e)+F(u-r,e))
            for u,v,s,j in col:
                phi+=Q(t*s,8)*(F(r+v,1)-F(l+v,-1)-F(r+u,-1)+F(l+u,1))
    def T(k,j,q):
        total=Q(0)
        for l,r,t,i in cols[k]:
            if q*l>=1:
                break
            for u,v,s,h in cols[j]:
                if u>=q*r:
                    break
                total+=t*s*max(0,min(q*r,v)-max(q*l,u))
        return total/q
    disc=U2+ln(3)/2
    phi+=disc*sum(t*t*(r-l) for col in cols.values() for l,r,t,i in col)/4
    phi+=disc*T(1,5,1)/2
    for q,p in prime_powers(12*N+11):
        if p in (2,3):
            cost=sum(T(k,j,q) for k in cols for j in cols)/2
        elif q%12 in (1,11):
            cost=T(1,1,q)+T(5,5,q)
        else:
            cost=T(1,5,q)+T(5,1,q)
        phi+=ln(p)*cost/2
    # Subtract the average credit in check_cost.py.
    KJ=phi+A+G/10**10
    for name,value in [('H lower',H),('L1 upper',L),('V2 upper',V),('G upper',G),
                       ('Phi upper',phi),('A upper',A),('before credits upper',KJ)]:
        # Print outward decimal bounds with no conversion to float.
        places=10**10
        v=value*places
        z=v.__floor__() if 'lower' in name else v.__ceil__()
        print(name, f'{z//places}.{z%places:010d}')
    return KJ, G, H, L, V
