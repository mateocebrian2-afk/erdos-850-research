"""Two local orders and three-prime separation for ORDER_BOUND.md. Use python-flint and assertions."""
from fractions import Fraction as Q
import json
from pathlib import Path
from check_half import separate
from check_seven import local_order, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")


def verify():
    N=1891
    peak=Q()
    end=29000
    total=intervals=0
    directory=Path(__file__).parent
    files=list(directory.glob('order_bound_*.json'))
    for i in range(len(files)):
        data=json.loads((directory/f'order_bound_{i}.json').read_text())
        assert data['parameters']==[23,3,N]
        polys=[tuple(map(tuple,p)) for p in data['polynomials']]
        for p in polys:
            assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
            assert len({(i,j) for i,j,c in p})==len(p)
        used=set()
        for lo,hi,a,b,mods in data['rows']:
            assert 0<=lo<=end<hi<=100000
            end=hi
            for n,idx in (a,b):
                assert all(type(v)==int for v in (n,idx,lo,hi))
                assert 0<=idx<len(polys)
                used.add(idx)
                p=polys[idx]
                assert 0<n<=3*local_order(p,Q(23,3),1)
                assert 0<n<=3*local_order(p,Q(23,3),-1)
                W=Q(2*n,23)
                C=Q(51,50)*W
                for t in (Q(lo,100000),Q(hi,100000)):
                    value=Q()
                    for i,j,c in p:
                        delta=t*i+(1-t)*j-W
                        assert delta<0
                        value+=abs(c)*upper_power(max(N*delta+C,-abs(c).bit_length()-50))
                    assert value<1
                    peak=max(peak,value)
            separate(polys[a[1]],polys[b[1]],mods)
            intervals+=1
        assert len(used)==len(polys)
        total+=len(polys)
    assert end>=90000
    print('bits',N,'polynomials',total,'intervals',intervals,
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    verify()
