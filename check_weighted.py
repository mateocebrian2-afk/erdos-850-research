"""Exact verifier of the weighted third order. Run with assertions enabled."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
from check_seven import Poly, coefficients, local_order, upper_power
from check_third import separate

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [(168,0,8,0), (168,3,7,0), (168,-3,7,0), (210,3,8,0),
         (1000,0,8,1), (1000,3,8,1)]
assert 1024**50 < 509**50 * 2**51


@lru_cache(None)
def weighted_order(p,z0):
    _,_,parts = coefficients(p)
    return min(3*i+j for j,f in enumerate(parts)
               for i,c in enumerate(f(Poly([z0,1])).coeffs()) if c)


def size(p,M,B,loss,n,r,t,C):
    w = Q(n,8)+Q(n,M)
    penalty = Q(51,50)*w + n*loss + C*r
    total=Q()
    for i,j,c in p:
        delta = t*i+(1-t)*j-w-t*Q(33*r,100)
        assert delta < 0
        total += abs(c)*upper_power(B*delta+penalty)
    assert total < 1
    return total


def verify(B,z0,M,loss):
    path = Path(__file__).with_name(f'weighted_{B}_{z0}.json')
    data=json.loads(path.read_text())
    assert data['parameters']==[8,M,B,loss,z0]
    polys=[tuple(map(tuple,p)) for p in data['polynomials']]
    for p in polys:
        assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
        assert len({(i,j) for i,j,c in p})==len(p)
    C=1+Q(51,150) if z0 else Q()
    assert Q(B-2,8)-1 >= 9
    assert Q(1,8)-Q(5,4*B) >= Q(8,100)
    assert (1+C/B)*Q(100,133)<=Q(78,100)
    used=set()
    peak=Q()
    end=8000
    for lo,hi,a,b in data['rows']:
        assert 0<=lo<=end<hi<=100000
        end=hi
        for n,r,idx in (a,b):
            assert all(type(v)==int for v in (n,r,idx,lo,hi))
            assert 0<=idx<len(polys)
            used.add(idx)
            p=polys[idx]
            assert 0<n<=min(local_order(p,8,1),local_order(p,M,-1))
            assert 0<=r<=weighted_order(p,z0)
            for x in (lo,hi):
                peak=max(peak,size(p,M,B,loss,n,r,Q(x,100000),C))
        separate(polys[a[2]],polys[b[2]])
    assert end>=78000
    assert len(used)==len(polys)
    print('B',B,'center',z0,'M',M,'polynomials',len(polys),'intervals',len(data['rows']),
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    for args in CASES:
        verify(*args)
    print('All six weighted certificates verified')
