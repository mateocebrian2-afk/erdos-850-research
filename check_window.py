"""Exact unequal local orders for WINDOW.md. Use python-flint and assertions."""
from fractions import Fraction as Q
import json
from pathlib import Path
from check_half import separate
from check_seven import local_order, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")


def verify(u,e,v,f,N,loss,start,target):
    peak=Q()
    end=start
    total=intervals=0
    directory=Path(__file__).parent
    files=list(directory.glob(f'win_{N}_{v}_*.json'))
    for i in range(len(files)):
        data=json.loads((directory/f'win_{N}_{v}_{i}.json').read_text())
        assert data['parameters']==[u,e,v,f,N,loss]
        polys=[tuple(map(tuple,p)) for p in data['polynomials']]
        for p in polys:
            assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
            assert len({(i,j) for i,j,c in p})==len(p)
        used=set()
        for lo,hi,a,b,mods in data['rows']:
            assert 0<=lo<=end<hi<=100000
            end=hi
            for n,m,idx in (a,b):
                assert all(type(v)==int for v in (n,m,idx,lo,hi))
                assert 0<=idx<len(polys)
                used.add(idx)
                p=polys[idx]
                assert 0<n<=e*local_order(p,Q(u,e),1)
                assert 0<m<=f*local_order(p,Q(v,f),-1)
                W=Q(n,u)+Q(m,v)
                C=Q(51,50)*W+loss*Q(n,e)
                for t in (Q(lo,100000),Q(hi,100000)):
                    value=Q()
                    for i,j,c in p:
                        delta=t*i+(1-t)*j-W
                        assert delta<0
                        value+=abs(c)*upper_power(max(N*delta+C,-abs(c).bit_length()-50))
                    assert value<1
                    peak=max(peak,value)
            separate(polys[a[2]],polys[b[2]],mods)
            intervals+=1
        assert len(used)==len(polys)
        total+=len(polys)
    assert end>=target
    print('bits',N,'polynomials',total,'intervals',intervals,
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    verify(31,4,6,1,368,0,10000,90000)
    verify(31,4,6,1,12000,1,10000,90000)
    verify(31,4,31,4,368,0,10000,29000)
    verify(38,5,38,5,1216,0,29000,90000)
