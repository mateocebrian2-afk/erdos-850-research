"""Simultaneous multiplicity and modular initial-form test for HALF_BOUND.md."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
from math import comb
from check_seven import Poly, coefficients, local_order, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(None)
def frontier(p,z0):
    # Keep only coordinatewise minimal terms in the cleared third chart.
    _,J,parts=coefficients(p)
    T=Poly([0,1])
    Z=2*T+3 if z0 else T
    W=(T+1)*(T+2) if z0 else T*T-1
    c=1 if z0 else 2
    initial=[f(Z)*W**(J-j) for j,f in enumerate(parts)]
    out=[]
    for b in range(J+1):
        a=sum((comb(j,b)*initial[j]*(-c*T)**(j-b) for j in range(b,J+1)),Poly([]))
        if a:
            i=next(i for i,v in enumerate(a.coeffs()) if v)
            if not out or i<out[-1][0]:
                out.append((i,b,int(a[i])))
    assert out
    return tuple(out)


@lru_cache(None)
def faces(f,g):
    slopes=sorted({Q(i-u,v-j) for a in (f,g) for i,j,c in a for u,v,d in a if v>j})
    samples=[Q(1)]
    if slopes:
        samples=slopes+[slopes[0]/2,slopes[-1]+1]+[(x+y)/2 for x,y in zip(slopes,slopes[1:])]
    def initial(a,t):
        low=min(i+t*j for i,j,c in a)
        return tuple((i,j,c) for i,j,c in a if i+t*j==low)
    return {(initial(f,t),initial(g,t)) for t in samples}


def lifts(f,g,l):
    for pair in faces(f,g):
        if any(len(a)==1 and a[0][2]%l for a in pair):
            continue
        for u in range(1,l):
            for v in range(1,l):
                if all(sum(c*pow(u,i,l)*pow(v,j,l) for i,j,c in a)%l==0 for a in pair):
                    return False
    return True


@lru_cache(None)
def residues(p,l):
    zeros=set()
    for z in range(l):
        row=[0]*(1+max(j for i,j,c in p))
        for i,j,c in p:
            row[j]=(row[j]+c*pow(z,i,l))%l
        for h in range(l):
            if (2+(z-1)*h)*(2+(z+1)*h)%l==0:
                continue
            if not sum(c*pow(h,j,l) for j,c in enumerate(row))%l:
                zeros.add((z,h))
    return zeros


def separates(p,q,z0,l):
    for z,h in residues(p,l)&residues(q,l):
        # 2(z-z0) and 2(z-z0)+(z^2-1)h represent 4A/d and 4B/d.
        if ((z-z0)%l==0)!=((2*(z-z0)+(z*z-1)*h)%l==0):
            continue
        if (z,h)!=(z0%l,0) or not lifts(frontier(p,z0),frontier(q,z0),l):
            return False
    return True


def size(p,B,n,r,s,t,z0):
    x=Q(30*r-s,179)
    y=Q(6*s-r,179)
    assert min(x,y)>=0 and 6*x+y==r and x+30*y==s
    _,J,_=coefficients(p)
    penalty=Q(51,50)*Q(4*n,15)+Q(21,10)*y
    if z0:
        penalty+=Q(51,50)*x+max(J,x+y)
    V=Q(4*n,15)+t*x+(1+t)*y-max(x,y)/20
    total=Q()
    for i,j,c in p:
        delta=t*i+(1-t)*j-V
        assert delta<0
        total+=abs(c)*upper_power(B*delta+penalty)
    assert total<1
    return total


def verify(B,z0):
    path=Path(__file__).with_name(f'faces_{z0}.json')
    data=json.loads(path.read_text())
    assert data['parameters']==[6,30,B,5,z0]
    polys=[tuple(map(tuple,p)) for p in data['polynomials']]
    for p in polys:
        assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
        assert len({(i,j) for i,j,c in p})==len(p)
    assert Q(B-2,8)-1>=9
    assert Q(1,8)-Q(5,4*B)>=Q(1,10)
    used=set()
    peak=Q()
    end=10000
    for lo,hi,a,b,mods in data['rows']:
        assert 0<=lo<=end<hi<=100000
        end=hi
        for n,r,s,idx in (a,b):
            assert all(type(v)==int for v in (n,r,s,idx,lo,hi))
            assert 0<=idx<len(polys)
            used.add(idx)
            p=polys[idx]
            assert 0<n<=min(local_order(p,Q(15,2),1),local_order(p,Q(15,2),-1))
            f=frontier(p,z0)
            L=min(6*i+j for i,j,c in f)
            U=min(i+30*j for i,j,c in f)
            assert 0<=r<=L and 0<=s<=U
            for point in (lo,hi):
                peak=max(peak,size(p,B,n,r,s,Q(point,100000),z0))
        assert len(mods)==len(set(mods))==3
        for l in mods:
            assert type(l)==int and 3<=l<=43 and all(l%d for d in range(2,l))
            assert separates(polys[a[3]],polys[b[3]],z0,l)
    assert end>=90000
    assert len(used)==len(polys)
    print('bits',B,'center',z0,'polynomials',len(polys),'intervals',len(data['rows']),
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__=='__main__':
    for z0 in (0,3):
        verify(315,z0)
