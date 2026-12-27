"""Independent polynomial and interval checks, Python 3 + SymPy."""
import sympy as sp
from math import gcd
from fractions import Fraction as Q
import json
from pathlib import Path
assert __debug__
x,y=sp.symbols('x y')
def poly(t):return sp.Poly(t,x,y,domain='ZZ')
points=(-1,0,1)
def strip(A,B):
    for h in [x-z for z in points]+[y-z for z in points]+[x-y,x**3-y,x**4-2*x*y+y**2]:
        while True:
            a,r=A.div(poly(h))
            b,s=B.div(poly(h))
            if r or s:break
            A,B=a,b
    return A,B
def local(P,z):
    return [(i,j,int(c))for (i,j),c in P.shift_list([z,z]).terms()]
def minima(t):
    front=[]
    for i,j,c in sorted(t):
        if not front or j<front[-1][1]:front.append((i,j,c))
    return front
def check(A,B,p):
    A,B=strip(A,B)
    ok=set(range(p))-{0,1,p-1}
    def value(L,a,b):
        return sum(c*pow(a,i,p)*pow(b,j,p) for i,j,c in L)%p
    C,D=local(A,0),local(B,0)
    assert all(value(C,a,b) or value(D,a,b) for a in ok for b in ok)
    for z in points:
        L=[minima(local(P,z))for P in (A,B)]
        jumps=sorted({Q(i-u,v-j)for t in L for i,j,c in t for u,v,d in t if i>u})
        tests=jumps+[(a+b)/2 for a,b in zip([Q(0)]+jumps,jumps+[max(jumps+[Q(0)])+1])]
        for q in tests:
            def lead(t):
                w=min(i+q*j for i,j,c in t)
                return [(i,j,c)for i,j,c in t if i+q*j==w]
            E,F=map(lead,L)
            if any(len(t)==1 and t[0][2]%p for t in (E,F)):continue
            assert all(value(E,a,b) or value(F,a,b) for a in range(1,p)for b in range(1,p))
rows=json.loads(Path(__file__).with_name('intervals.json').read_text())
assert Q(3,2)*(Q(51,100)+Q(129,8192))<Q(789,1000)
for z in [0,1]:
    edges=set()
    for lo,hi,(index,n,m,p,*data) in rows:
        if index!=z:continue
        assert sp.isprime(p) and p>3 and 0<n==m<=100
        edges.update(range(lo,hi))
        pair=[poly(sum(c*x**i*y**j for i,j,c in f)) for f in data]
        check(*pair,p)
        for f in pair:
            for h in points:
                for i,j,c in local(f,h):
                    assert (i+2*j if z==h else 6*i+2*j)>=n
            for b in [lo,hi]:
                cost=Q(0)
                for i,j,c in local(f,0):
                    # 6000 times the exponent margin
                    d=n*(2970+2*b)-6*i*b-6000*j
                    assert d>0
                    cost+=Q(abs(c),2**(64*d//6000))
                assert cost< Q(1,2**((n+1)//2+1))
        print('type',z,'prime',p,'interval',lo,hi,'passed')
    assert set(range(490,789))<=edges
print('All intervals verified by direct initial forms and exact integer exponents')
