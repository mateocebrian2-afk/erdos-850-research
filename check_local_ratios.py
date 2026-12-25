"""Exact checks for LOCAL_RATIOS.md. Python 3 and python-flint, assertions on."""
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
from check_strict_bound import source
from check_seven import coefficients, Poly
from check_faces import lifts, residues

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [(15000,50000),(20000,10000),(30000,4000),(50000,3000)]


@lru_cache(None)
def expand(name,idx):
    p = tuple(map(tuple,source(name)[idx]))
    assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
    assert len({(i,j) for i,j,c in p})==len(p)
    # Both signed charts agree up to an overall sign.
    assert len({(i+j)%2 for i,j,c in p})==1
    _,J,parts = coefficients(p)
    assert J>0
    powers = [f(Poly([-1,2]))*Poly([1,-1])**(J-j) for j,f in enumerate(parts)]
    front = []
    for s in range(J+1):
        a = sum((powers[j]*comb(j,s)*(-1)**s for j in range(s,J+1)),Poly([]))
        if a:
            r = next(i for i in range(a.degree()+1) if a[i])
            if not front or front[-1][0]>r:
                front.append((r,s,int(a[r])))
    assert front
    return p,J,tuple(front),int(parts[J](1))


@lru_cache(None)
def local(a,b,ell):
    assert type(ell)==int and 3<=ell<=101 and all(ell%d for d in range(2,isqrt(ell)+1))
    p,_,f,c = expand(*a)
    q,_,g,d = expand(*b)
    assert c%ell or d%ell
    assert lifts(f,g,ell)
    common = residues(p,ell) & residues(q,ell)
    if common:
        assert common=={(0,0)}
        P,R = ({(i,j):v for i,j,v in poly} for poly in (p,q))
        assert not P.get((0,0)) and not R.get((0,0))
        assert (P.get((1,0),0)*R.get((0,1),0)-P.get((0,1),0)*R.get((1,0),0))%ell


def verify(bits,den,rows):
    end = 10000
    peak = Q()
    for lo,hi,a,b,ell in rows:
        assert type(lo)==type(hi)==int and end==lo<hi<=90000
        end = hi
        for n,name,idx in (a,b):
            assert type(n)==type(idx)==int and n>0 and idx>=0
            p,J,front,_ = expand(name,idx)
            assert n<=min(10*i+77*j for i,j,c in front)
            loss = max(0,77*J-n)
            # All terms use one common denominator 77*den*100000.
            scale = 77*den*100000
            for t in (lo,hi):
                value = Q()
                for i,j,c in p:
                    w = 100000*j+t*(i-j)
                    gap = (2*n*den-loss)*100000-77*den*w
                    assert gap>0
                    num = 10*bits*gap-117*n*den*100000
                    exponent = max(-(num//(10*scale)),-abs(c).bit_length()-50)
                    value += abs(c)*Q(2)**exponent
                assert value<1,(lo,name)
                peak = max(peak,value)
        local(tuple(a[1:]),tuple(b[1:]),ell)
    assert end==90000
    print('bits',bits,'denominator exponent',Q(1,den),'rows',len(rows),
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('local_ratios.json').read_text())
    assert len(data)==len(CASES)
    for (bits,den),rows in zip(CASES,data):
        verify(bits,den,rows)
