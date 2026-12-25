"""Exact verifier for THIRD_SUPPORT.md. Requires check_seven.py and python-flint."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
from check_seven import Poly, coefficients, local_order, resultant, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [(8,7,10),(9,5,6),(10,19,20)]
assert 1024**50 < 509**50 * 2**51


@lru_cache(None)
def third_order(p,z0):
    # Shift Z to z0 + T and compute the minimum total degree in T,H.
    _,_,parts = coefficients(p)
    return min(i+j for j,f in enumerate(parts)
               for i,c in enumerate(f(Poly([z0,1])).coeffs()) if c)


@lru_cache(None)
def separate(p,q):
    r = resultant(p,q)
    assert r
    for h in range(-4,5):
        while r(h)==0:
            r,rem=divmod(r,Poly([-h,1]))
            assert not rem
    for l in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107):
        if all(r(t)%l for t in range(l)):
            return
    assert not any(abs(x)>=5 for x,e in r.roots())


def size(p,L,B,loss,n,m,t,sigma,C):
    w = Q(2*n,L)
    penalty = Q(51,50)*w + n*loss + C*m
    total=Q()
    for i,j,c in p:
        delta = t*i+(1-t)*j-w-sigma*t*m
        assert delta < 0
        total += abs(c)*upper_power(B*delta+penalty)
    assert total < 1
    return total


def verify(L,u,v,z0):
    path = Path(__file__).with_name(f'third_{L}_{z0}.json')
    data=json.loads(path.read_text())
    assert data['parameters']==[L,u,v,z0]
    assert [a[:2] for a in data['cases']]==[[21*L,0],[1000,1]]
    polys=[tuple(map(tuple,p)) for p in data['polynomials']]
    for p in polys:
        assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
        assert len({(i,j) for i,j,c in p})==len(p)
    sigma=Q(u,v)
    C=1+Q(51,50)*sigma if z0 else Q()
    used=set()
    counts=[]
    peak=Q()
    for B,loss,rows in data['cases']:
        assert Q(B-2,L)-1 >= 9
        assert Q(1,L)-(1+Q(2,L))/B >= Q(8,100)
        assert (1+C/B)/(1+sigma)<=Q(63,100)
        end=8000
        for lo,hi,a,b in rows:
            assert 0<=lo<=end<hi<=100000
            end=hi
            for n,m,idx in (a,b):
                assert all(type(v)==int for v in (n,m,idx,lo,hi))
                assert 0<=idx<len(polys)
                used.add(idx)
                p=polys[idx]
                assert 0<n<=min(local_order(p,L,s) for s in (-1,1))
                assert 0<=m<=third_order(p,z0)
                for x in (lo,hi):
                    peak=max(peak,size(p,L,B,loss,n,m,Q(x,100000),sigma,C))
            separate(polys[a[2]],polys[b[2]])
        assert end>=63000
        counts.append(len(rows))
    assert len(used)==len(polys)
    print('L',L,'center',z0,'polynomials',len(polys),'odd/even intervals',*counts,
          'bound below',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    for args in CASES:
        for center in (0,3):
            verify(*args,center)
    print('All six certificates verified')
