"""Exact margins and symbolic row tests for the nine-prime note, Python 3.9+."""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")

def exp_greater(x, target, n=100):
    term = total = F(1)
    for k in range(1, n+1):
        term *= x/k
        total += term
    assert total > target

def exp_less(x, target, n=40):
    term = total = F(1)
    for k in range(1, n+1):
        term *= x/k
        total += term
    assert F(0) < x < n+1 and total+term*x/(n+1-x) < target

exp_less(F(69,100),2)
exp_greater(F(7,10),2)
exp_less(F(1),3)
exp_greater(F(11,10),3)
exp_greater(F(1,10),F(11,10))
assert 72 < 220*F(69,100)**3
for T, B, cap, K in [(10**7,16*10**14,36,242), (10**6,4*10**6,16,220)]:
    exp_greater(cap-F(1,2),B)
    assert K*cap**2 < F(19,100)*T
    # max{log(c*T^s)+1/2,11}^2/T decreases for s<=2 since 11>2s.
    print("Bugeaud-Laurent cutoff",T,"max upper bound",cap,"slack",F(19,100)*T-K*cap**2)
# x>552. Compare L+2log(2x) with .19x at 552 and differentiate.
exp_greater(F(8),1104)
assert F(552,100)+F(14,10)+16 < F(19,100)*552
assert F(1,100)+F(2,552) < F(19,100)
assert F(7,10) < F(552,100)
# K rounded up using sqrt(3)<1.733.
assert 1733**2>3*10**6
K = F(14,10)*30**6*3**4*F(1733,1000)
for label, factor in [('pair',4),('square',8*F(17,10))]:
    upper = factor*K*F(11,10)/F(9,10)
    assert upper < 25*10**11
    print("Matveev",label,"constant <",int(upper)+1)

D, L = 6, 32
cols = [(e,a,b,j) for e in range(L+1) for a in range(D+1)
        for b in range(2) for j in range(2) if a+b+j<=D]
N = len(cols)
index = {v:k for k,v in enumerate(cols)}
source = [(e,a,b,j) for e,a,b,j in cols if e+a+a//2 <= L]
degree = sum(a+b+j for e,a,b,j in cols)
mass = sum(a for e,a,b,j in source)
orders = sum(max(0,N-J*(L+1)-sum(i//2 for i in range(J))) for J in range(1,4*D+1))
infty = degree+F(N*L,100)
saving = 2*min(F(9,10)*mass,F(1,5)*orders)-infty
assert (N,degree,mass,orders)==(792,2739,1682,8295)
assert saving==F(879,25) and saving>7
print("coordinates",N,"degrees",degree,"ordinary weight",mass,"rise weight",orders)
print("infinity cost",infty,"minimum saving for two selected primes",saving)

def multiply(poly, terms, s):
    # Monomial exponents are for C, lambda, m, H in this order.
    result = defaultdict(int)
    for (e,a,b,j),v in poly.items():
        for (f,l,h),w in terms.items():
            r,t,k = e+f,a+l,b+h
            if k<2:
                result[r,t,k,j] += v*w
            else:
                assert k==2
                result[r+1,t+2,0,j] += v*w
                result[r,t,1,j] -= s*v*w
                result[r,t,0,j] -= 2*v*w
    return {i:v for i,v in result.items() if v}

def rows(terms, s):
    for e,a,b,j in source:
        poly = {(e,b,0,j):1}
        for _ in range(a):
            poly = multiply(poly,terms,s)
        yield {index[i]:v for i,v in poly.items()}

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

for ti,tj in [(-2,-1),(1,2)]:
    forms = [{(0,0,1):1,(0,1,0):-1}, {(0,0,1):1}]
    for t,other in [(ti,tj),(tj,ti)]:
        forms.append({(0,0,1):1,(1,0,1):1,(0,0,0):other,(1,0,0):t,(1,1,0):-2})
    ranks = [rank_mod(rows(P,ti+tj)) for P in forms]
    assert ranks==[len(source)]*4
    print("shifts",(ti,tj),"selected rows",len(source),"ranks mod 1009 for n,m,Pi,Pj",ranks)
print("PASS")
