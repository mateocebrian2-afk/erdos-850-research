"""Third-position excess for 15/2 < Lambda < 8, see PAIR_BOUND.md."""
from fractions import Fraction as Q
import json
from pathlib import Path
from check_seven import coefficients, local_order, upper_power
from check_faces import frontier, separates

if not __debug__:
    raise RuntimeError("Enable assertions")


def verify(N,z0):
    data=json.loads(Path(__file__).with_name(f'excess_{N}_{z0}.json').read_text())
    assert data['parameters']==[4,20,N,15,z0]
    polys=[tuple(map(tuple,p)) for p in data['polynomials']]
    for p in polys:
        assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
        assert len({(i,j) for i,j,c in p})==len(p)
    peak=Q()
    end=10000
    used=set()
    for lo,hi,a,b,mods in data['rows']:
        assert 0<=lo<=end<hi<=100000
        end=hi
        for n,r,s,idx in (a,b):
            assert all(type(v)==int for v in (n,r,s,idx,lo,hi))
            assert 0<=idx<len(polys)
            used.add(idx)
            p=polys[idx]
            assert 0<n<=min(local_order(p,8,1),local_order(p,8,-1))
            f=frontier(p,z0)
            assert 0<=r<=min(4*i+j for i,j,c in f)
            assert 0<=s<=min(i+20*j for i,j,c in f)
            x,y=Q(20*r-s,79),Q(4*s-r,79)
            assert min(x,y)>=0 and 4*x+y==r and x+20*y==s
            _,J,_=coefficients(p)
            C=Q(51,50)*Q(n,4)+n*(N==2500)+Q(21,10)*y
            if z0:
                C+=Q(51,50)*x+max(J,x+y)
            for point in (lo,hi):
                t=Q(point,100000)
                W=Q(n,4)+t*x+(1+t)*y-Q(3,20)*max(x,y)
                value=Q()
                for i,j,c in p:
                    delta=t*i+(1-t)*j-W
                    assert delta<0
                    value+=abs(c)*upper_power(N*delta+C)
                assert value<1
                peak=max(peak,value)
        assert len(mods)==len(set(mods))==3
        for l in mods:
            assert type(l)==int and 3<=l<=43 and all(l%d for d in range(2,l))
            assert separates(polys[a[3]],polys[b[3]],z0,l)
    assert end>=90000 and len(used)==len(polys)
    print('bits',N,'center',z0,'polynomials',len(polys),'intervals',len(data['rows']),
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    for N in (368,2500):
        for z0 in (0,3):
            verify(N,z0)
