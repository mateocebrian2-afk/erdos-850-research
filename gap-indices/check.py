"""Verify the finite-dimensional margins and the two sets of form ranks.
Python 3.9+. The sparse pivot routine is adapted from gap-nine/check.py.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

cols = [(e,a,b,j) for e in range(37) for a in range(7)
        for b in range(2) for j in range(2) if a+b+j<=6]
index = {v:k for k,v in enumerate(cols)}
padic = [(e,a,b,j) for e,a,b,j in cols if e+a+a//2 <= 36]
real = [(e,b,a) for e in range(34) for b in range(2)
        for a in range(b-6,7-b)]
assert (len(cols),len(real)) == (888,816)
mass = sum(a for e,a,b,j in padic)
cost = Q(36*888,100)+sum(b for e,b,a in real)+6*(888-816)
gain = Q(9,10)*mass
assert (mass,cost,gain-cost)==(1926,Q(112568,100),Q(60772,100))
print("coordinates",len(cols),"finite rows",len(padic),"real rows",len(real))
print("finite weight",mass,"archimedean cost",cost,"net saving",gain-cost)

def rank_mod(vectors, p=1009):
    assert all(p%d for d in range(2,isqrt(p)+1))
    pivots = {}
    for row in vectors:
        while row:
            i = min(row)
            if i not in pivots:
                inv = pow(row[i],-1,p)
                pivots[i] = {k:v*inv%p for k,v in row.items()}
                break
            c = row[i]
            for k,v in pivots[i].items():
                row[k] = (row.get(k,0)-c*v)%p
                if row[k]==0:
                    del row[k]
    return len(pivots)

# Monomials in C, lambda, m and J' = sqrt(D) J. In the real test this
# rescales columns and the denominator of U is cleared in each row.
def times(poly, terms, S, square=()):
    out = defaultdict(int)
    def add(e,a,b,j,value):
        if not value:
            return
        if j>=2:
            for i,h,v in square:
                add(e,a+i,b+h,j-2,value*v)
        elif b>=2:
            add(e+1,a+2,b-2,j,value)
            add(e,a,b-1,j,-S*value)
            add(e,a,b-2,j,-2*value)
        else:
            out[e,a,b,j] += value
    for (e,a,b,j),v in poly.items():
        for (f,l,h,u),w in terms.items():
            add(e+f,a+l,b+h,j+u,v*w)
    return {i:v for i,v in out.items() if v}

def row(poly,e,b):
    return {index[f+e,a+b,h,j]:v for (f,a,h,j),v in poly.items()}

def finite_rows(P,S):
    powers=[{(0,0,0,0):1}]
    for _ in range(6):
        powers.append(times(powers[-1],P,S))
    for e,a,b,j in padic:
        yield row({(f,d,h,j):v for (f,d,h,_),v in powers[a].items()},e,b)

def real_rows(S,s,t,z):
    # v = m+z*lambda.
    sq = [(0,2,1),(1,1,2*z),(2,0,z*z),
          (0,1,s+t),(1,0,z*(s+t)),(0,0,s*t)]
    powers = {0:{(0,0,0,0):1}}
    for sign in (-1,1):
        U={(0,0,1,0):2,(0,1,0,0):2*z,(0,0,0,0):s+t,(0,0,0,1):sign*2}
        for a in range(1,7):
            powers[sign*a]=times(powers[sign*(a-1)],U,S,sq)
    for e,b,a in real:
        yield row(powers[a],e,b)

for ti,tj in [(-2,-1),(1,2)]:
    S = ti+tj
    forms=[{(0,0,1,0):1,(0,1,0,0):-1}, {(0,0,1,0):1}]
    for t,other in [(ti,tj),(tj,ti)]:
        forms.append({(0,0,1,0):1,(1,0,1,0):1,(0,0,0,0):other,
                      (1,0,0,0):t,(1,1,0,0):-2})
    fp=[rank_mod(finite_rows(P,S)) for P in forms]
    rp=[rank_mod(real_rows(S,s,t,z)) for z in (-1,0)
        for s,t in combinations(sorted((0,ti,tj)),2)]
    assert fp==[len(padic)]*4 and rp==[len(real)]*6
    print("shifts",(ti,tj),"finite ranks",fp,"real ranks",rp)

# Trace recurrences, the two short factors, derivatives and small primes.
for T in range(-10,11):
    v=[2,T]
    for j in range(2,202):
        v.append(T*v[-1]-v[-2])
    for l in range(3,202,2):
        f=1+sum(v[1:(l+1)//2])
        g=1+sum((-1)**i*v[i] for i in range(1,(l+1)//2))
        assert v[l]-2==(T-2)*f*f and v[l]+2==(T+2)*g*g
        assert 24*sum(i*i for i in range(1,(l+1)//2))==l*(l*l-1)
        if l%3:
            assert f%2 and f%3 and g%2 and g%3
    assert v[4]-2==(T*T-4)*T*T
assert Q(1,3)<Q(2,5) and Q(99,300)>Q(306,1000)+Q(2,100)
assert Q(1,5)<Q(1,5)+Q(13,2200)
assert Q(1,97)>Q(1,100) and Q(1,199)>Q(1,200)
assert Q(1,293)>Q(1,300)
assert Q(1,7)<Q(1,5) and Q(1,4)<Q(2,5)
assert Q(1,3)<Q(46,100)
print("Trace sample and exponent checks PASS")
