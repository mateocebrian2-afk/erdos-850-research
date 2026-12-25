"""Verify QUARTER_BOUND.md, including the three-prime separation test."""
from fractions import Fraction as Q
import json
from pathlib import Path
from check_seven import local_order, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")


def separate(p,q,mods):
    assert len(mods)==len(set(mods))==3
    a={(i,j):c for i,j,c in p}
    b={(i,j):c for i,j,c in q}
    det=a.get((1,0),0)*b.get((0,1),0)-a.get((0,1),0)*b.get((1,0),0)
    for l in mods:
        assert type(l)==int and 3<=l<=71 and all(l%d for d in range(2,l))
        for z in range(l):
            for h in range(l):
                if (2+(z-1)*h)*(2+(z+1)*h)%l==0:
                    continue
                if any(sum(c*pow(z,i,l)*pow(h,j,l) for i,j,c in f)%l for f in (p,q)):
                    continue
                assert z==h==0 and (0,0) not in a and (0,0) not in b and det%l


def verify(bits,loss,names):
    peak=Q()
    end=10000
    total=intervals=0
    assert Q(4,29)-(1+Q(8,29))/bits>=Q(1,10)
    assert Q(4*(bits-2),29)-1>=9
    for name in names:
        data=json.loads(Path(__file__).with_name(name).read_text())
        assert data['parameters']==[29,4,bits,loss]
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
                assert 0<n<=4*min(local_order(p,Q(29,4),sign) for sign in (-1,1))
                W=Q(2*n,29)
                C=Q(51,50)*W+loss*Q(n,4)
                for t in (Q(lo,100000),Q(hi,100000)):
                    value=Q()
                    for i,j,c in p:
                        delta=t*i+(1-t)*j-W
                        assert delta<0
                        value+=abs(c)*upper_power(bits*delta+C)
                    assert value<1
                    peak=max(peak,value)
            separate(polys[a[1]],polys[b[1]],mods)
            intervals+=1
        assert len(used)==len(polys)
        total+=len(polys)
    assert end>=90000
    print('bits',bits,'polynomials',total,'intervals',intervals,
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    verify(609,0,['quarter_609_0.json','quarter_609_1.json'])
    verify(2500,1,['quarter_2500.json'])
    print('Certified both ranges for 29/4')
