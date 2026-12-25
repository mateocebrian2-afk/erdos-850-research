"""Verify HALF_BOUND.md, including the three-prime separation test."""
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
            rows=[]
            for f in (p,q):
                row=[0]*(1+max(j for i,j,c in f))
                for i,j,c in f:
                    row[j]=(row[j]+c*pow(z,i,l))%l
                rows.append(row)
            for h in range(l):
                if (2+(z-1)*h)*(2+(z+1)*h)%l==0:
                    continue
                if any(sum(c*pow(h,j,l) for j,c in enumerate(row))%l for row in rows):
                    continue
                assert z==h==0 and (0,0) not in a and (0,0) not in b and det%l


def verify(num,den,bits,loss,source,chunks,end_target=90000,mixed=False):
    names=["half_mixed_0.json"] if mixed else [f'half_{source}_{i}.json' for i in range(chunks)]
    peak=Q()
    end=10000
    total=intervals=0
    assert Q(den,num)-(1+Q(2*den,num))/bits>=Q(1,10)
    assert Q(den*(bits-2),num)-1>=9
    for name in names:
        data=json.loads(Path(__file__).with_name(name).read_text())
        assert data['parameters']==[num,den,source,0]+([6] if mixed else [])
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
                L=Q(num,den)
                M=Q(6) if mixed else L
                assert 0<n<=den*min(local_order(p,L,1),local_order(p,M,-1))
                W=Q(n,num)+Q(n,den)/M
                C=Q(51,50)*W+loss*Q(n,den)
                for t in (Q(lo,100000),Q(hi,100000)):
                    value=Q()
                    for i,j,c in p:
                        delta=t*i+(1-t)*j-W
                        assert delta<0
                        value+=abs(c)*upper_power(max(bits*delta+C,-abs(c).bit_length()-50))
                    assert value<1
                    peak=max(peak,value)
            separate(polys[a[1]],polys[b[1]],mods)
            intervals+=1
        assert len(used)==len(polys)
        total+=len(polys)
    assert end>=end_target
    print('bits',bits,'polynomials',total,'intervals',intervals,
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    verify(15,2,315,0,315,1,34400)
    verify(22,3,918,0,918,4)
    verify(15,2,1344,0,1344,10)
    verify(15,2,12000,1,1344,10)
    verify(15,2,315,0,315,1,mixed=True)
