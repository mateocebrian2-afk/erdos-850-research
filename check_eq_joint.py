"""Third-position inequalities, see EQUALITY_BOUND.md."""
from fractions import Fraction as Q
import json
from pathlib import Path
from check_seven import coefficients, local_order, upper_power
from check_faces import frontier, separates

if not __debug__:
    raise RuntimeError("Enable assertions")


def verify(m,k,margin,z0):
    N=782
    D=m*k-1
    data={'parameters':[m,k,N,margin,z0], 'rows':[], 'polynomials':[]}
    folder=Path(__file__).parent
    for part in range(len(list(folder.glob(f'eq_joint_{z0}_*.json')))):
        chunk=json.loads((folder/f'eq_joint_{z0}_{part}.json').read_text())
        assert chunk['parameters']==data['parameters']
        for lo,hi,a,b,mods in chunk['rows']:
            for rec in (a,b):
                assert 0<=rec[-1]<len(chunk['polynomials'])
                rec[-1]+=len(data['polynomials'])
            data['rows'].append([lo,hi,a,b,mods])
        data['polynomials'].extend(chunk['polynomials'])
    polys=[tuple(map(tuple,p)) for p in data['polynomials']]
    for p in polys:
        assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
        assert len({(i,j) for i,j,c in p})==len(p)
    peak=Q()
    end=29000
    used=set()
    for lo,hi,a,b,mods in data['rows']:
        assert 0<=lo<=end<hi<=100000
        end=hi
        for n,r,s,idx in (a,b):
            assert all(type(v)==int for v in (n,r,s,idx,lo,hi))
            assert 0<=idx<len(polys)
            used.add(idx)
            p=polys[idx]
            assert 0<n<=3*min(local_order(p,Q(23,3),1),local_order(p,Q(23,3),-1))
            f=frontier(p,z0)
            assert 0<=r<=min(m*i+j for i,j,c in f)
            assert 0<=s<=min(i+k*j for i,j,c in f)
            x,y=Q(k*r-s,D),Q(m*s-r,D)
            assert min(x,y)>=0 and m*x+y==r and x+k*y==s
            _,J,_=coefficients(p)
            C=Q(51,50)*Q(2*n,23)+Q(21,10)*y
            if z0:
                C+=Q(51,50)*x+max(J,x+y)
            for point in (lo,hi):
                t=Q(point,100000)
                W=Q(2*n,23)+t*x+(1+t)*y-Q(margin,100)*max(x,y)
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
    print('factors',m,k,'percent',margin,'bits',N,'center',z0,'polynomials',len(polys),'intervals',len(data['rows']),
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    for z0 in (0,3):
        verify(8,40,10,z0)
