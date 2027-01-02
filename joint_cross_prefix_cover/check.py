"""Exact joint-prefix coverage. Factor only bounded prefix integers.
The expensive 'oracle' is used solely in small test bands."""
from math import gcd, prod
from fractions import Fraction as F
import sys
from pathlib import Path
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"global_seventh_power_cover"))
from check import iroot, spf_table, factor

def threshold(X, g, alpha):
    return iroot(X**alpha.numerator, alpha.denominator*g)

def charts(X, bound, g, alpha):
    L = threshold(X,g,alpha)
    cap = max(L*L, iroot(bound+1,g))
    s = spf_table(cap)
    for q in range(L+1,cap+1):
        f = list(factor(q,s))
        if q//f[0][0] > L:
            continue
        mods = [p**(g*e) for p,e in f]
        if max(mods)>bound+1:
            continue
        m = q**g
        rad = prod(p for p,e in f if p!=2)
        assert prod(mods)==m and m%rad==0
        basis = [m//c * pow(m//c,-1,c) for c in mods]
        for offsets in product((-1,0,1), repeat=len(mods)):
            res = sum(-i*v for i,v in zip(offsets,basis)) % m
            yield res,m,rad

def crt(r,m,s,n):
    assert gcd(m,n)==1
    if n==1: return r,m
    if m==1: return s,n
    k = (s-r)*pow(m,-1,n)%n
    return r+m*k,m*n

def progression(r,m,lower,upper):
    first = lower+(r-lower)%m
    return range(first,upper+1,m)

def joint_candidates(X,Y,upper,lower=None):
    """N in [X,2X), M<=Y. Upper/lower: (block size, exponent alpha).
    Superset of exact common-rise predicate; no factoring of N or M."""
    a=list(charts(X,2*X-1,*upper))
    b=list(charts(X,Y,*lower)) if lower else [(0,1,1)]
    for rn,mn,pn in a:
        for rm,mm,pm in b:
            if gcd(pn,pm)!=1:
                continue
            nr,nmod=crt(rn,mn,rm%pm,pm)
            mr,mmod=crt(rm,mm,rn%pn,pn)
            for N in progression(nr,nmod,X,2*X-1):
                for M in progression(mr,mmod,2,min(Y,N-1)):
                    yield N,M

def strips(n,m):
    while n>1:
        d=gcd(n,m)
        if d==1: return False
        n//=d
    return True

def same_support(n,m):
    return strips(n,m) and strips(m,n)

def matches(N,M):
    return all(same_support(N+i,M+i) for i in (-1,0,1))

# Ratio intervals t_lower<=log M/log N<=t_upper.
# upper/lower alpha, g for each: all exact rational.
BANDS=[
 (F(0),F(7,8),(4,F(113,125)),None),
 (F(7,8),F(22,25),(4,F(113,125)),(4,F(7,1000))),
 (F(22,25),F(9,10),(4,F(113,125)),(4,F(43,1000))),
 (F(9,10),F(19,20),(4,F(113,125)),(4,F(187,1000))),
 (F(19,20),F(99,100),(7,F(103,125)),(4,F(545,1000))),
 (F(99,100),F(249,250),(7,F(103,125)),(7,F(73,100))),
 (F(249,250),F(1),(7,F(7,9)),(7,F(7,9))),
]

def ratio_ge(M,N,t):
    return M**t.denominator>=N**t.numerator

def ratio_le(M,N,t):
    return M**t.denominator<=N**t.numerator

def scan(X):
    """Complete conditional matching scan for sufficiently high X.
    Below the spectral height it is only a necessary-predicate experiment."""
    out=set()
    for lo,hi,up,dn in BANDS:
        Y=iroot((2*X)**hi.numerator,hi.denominator)
        for N,M in joint_candidates(X,Y,up,dn):
            if ratio_ge(M,N,lo) and ratio_le(M,N,hi) and matches(N,M):
                out.add((N,M))
    return out

def rises(N,M,g,vals):
    q=1
    for i in (-1,0,1):
        a,b=vals[N+i],vals[M+i]
        for p,e in a.items():
            f=b.get(p,0)
            if 0<f<e:
                q*=p**((e-f+1)//g)
    return q

def exact_cost(lo,hi,up,dn):
    g,a=up
    A=max(2*a/g,F(1,g))
    if dn is None:
        return max(A,1-(g-1)*a/g,hi,1+hi-a)
    h,b=dn
    B=max(2*b/h,hi/h)
    return max(A+B,1-(g-1)*a/g,hi-(h-1)*b/h,1+hi-a-b)

def main():
    total=0; tests=0; positive_double=0
    for X,Y in ((4,7),(8,15),(16,25),(32,55),(64,97),(100,181),(180,250)):
        S=spf_table(max(2*X,Y+1))
        vals={n:dict(factor(n,S)) for n in range(1,len(S))}
        pairs={(N,M) for N in range(X,2*X) for M in range(2,min(Y,N-1)+1)}
        for up,dn in (
            ((2,F(1,10)),None),((2,F(1,10)),(2,F(1,10))),
            ((3,F(1,5)),(2,F(1,5))),((4,F(1,4)),(3,F(1,4))),
            ((7,F(1,2)),(4,F(1,3)))):
            L=threshold(X,*up)
            L2=threshold(X,*dn) if dn else 0
            def predicate(N,M):
                return rises(N,M,up[0],vals)>L and (
                    not dn or rises(M,N,dn[0],vals)>L2)
            want={pair for pair in pairs if predicate(*pair)}
            got=set(joint_candidates(X,Y,up,dn))
            assert got<=pairs
            assert want=={pair for pair in got if predicate(*pair)},(X,up,dn,want-got)
            for N,M in got:
                oracle=all(vals[N+i].keys()==vals[M+i].keys() for i in (-1,0,1))
                assert matches(N,M)==oracle
            total+=len(want)
            if dn: positive_double+=len(want)
            tests+=1
    assert rises(7,5,2,{n:dict(factor(n,spf_table(8))) for n in range(1,9)})==2
    assert (7,5) in set(joint_candidates(4,7,(2,F(1,10)),(2,F(1,10))))
    assert positive_double>0
    exact=[F(971,1000),F(969,1000),F(953,1000),F(859,1000),F(621,1000),F(111,250),F(4,9)]
    assert [exact_cost(*b) for b in BANDS]==exact
    # Finite-price certificate independently checked with fractions.
    for lo,hi,(g,a),dn in BANDS:
        cap=F(91034,100000)-F(620,100000) if g==4 else F(83358,100000)-F(869,100000)
        assert a<cap
        if dn:
            g,b=dn
            if g==4:
                cap=F(91034,100000)*lo+F(62603,10000)*(lo-1)-F(620,100000)
            else:
                cap=F(83358,100000)*lo+F(86087,10000)*(lo-1)-F(869,100000)
            assert b<cap
    print("nonvacuous exact band comparisons",tests,"predicate occurrences",total,"double-rise occurrences",positive_double)
    print("cost exponents",*[str(x) for x in exact])
    for X in (50,100,200):
        assert scan(X)=={(N,M) for N in range(X,2*X) for M in range(2,N) if matches(N,M)}
    print("small full scan regression PASS (not a spectral verification)")
if __name__=="__main__":
    main()
