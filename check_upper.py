"""Verify the third upper-entry order with integer polynomial arithmetic."""
from functools import lru_cache
from fractions import Fraction as Q
import json
from pathlib import Path
from math import comb
from check_seven import Poly, coefficients, local_order, upper_power
from check_third import separate

if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(None)
def upper_order(p,z0):
    # Coefficients in S of W^J F(Z,(S-cT)/W), as polynomials in T.
    _,J,parts=coefficients(p)
    T=Poly([0,1])
    Z=2*T+3 if z0 else T
    W=(T+1)*(T+2) if z0 else T*T-1
    c=1 if z0 else 2
    initial=[f(Z)*W**(J-j) for j,f in enumerate(parts)]
    orders=[]
    for b in range(J+1):
        a=sum((comb(j,b)*initial[j]*(-c*T)**(j-b) for j in range(b,J+1)),Poly([]))
        if a:
            orders.append(16*b+next(i for i,v in enumerate(a.coeffs()) if v))
    return min(orders)


def size(p,B,loss,n,r,t,z0):
    _,J,_=coefficients(p)
    penalty = Q(51,50)*Q(n,4)+n*loss+Q(21,10)*Q(r,16)
    if z0:
        penalty += max(J,Q(r,16))
    total=Q()
    for i,j,c in p:
        delta = t*i+(1-t)*j-Q(n,4)-(1+t)*Q(19*r,320)
        assert delta < 0
        total += abs(c)*upper_power(B*delta+penalty)
    assert total < 1
    return total


def verify(B,z0,loss):
    path = Path(__file__).with_name(f'upper_16_{B}_{z0}.json')
    data=json.loads(path.read_text())
    assert data['parameters']==[16,B,loss,z0]
    polys=[tuple(map(tuple,p)) for p in data['polynomials']]
    for p in polys:
        assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
        assert len({(i,j) for i,j,c in p})==len(p)
    assert Q(B-2,8)-1 >= 9
    assert Q(1,8)-Q(5,4*B) >= Q(1,10)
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
            assert 0<n<=min(local_order(p,8,1),local_order(p,8,-1))
            assert 0<=r<=upper_order(p,z0)
            for x in (lo,hi):
                peak=max(peak,size(p,B,loss,n,r,Q(x,100000),z0))
        separate(polys[a[2]],polys[b[2]])
    assert end>=90000
    assert len(used)==len(polys)
    print('B',B,'center',z0,'polynomials',len(polys),'intervals',len(data['rows']),
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    for B,loss in [(168,0),(1000,1)]:
        for z0 in (0,3):
            verify(B,z0,loss)
    print('All four upper-entry certificates verified')
