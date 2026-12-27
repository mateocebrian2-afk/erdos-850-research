"""Audit the endpoint certificates with direct resultants and binomial expansions."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb
from pathlib import Path
from flint import fmpz_mpoly_ctx, fmpz_poly
from check_endpoint_weights import CASES

if not __debug__:
    raise RuntimeError("Enable assertions")

R=fmpz_mpoly_ctx.get(('x','y'))
x,y=R.gens()


@lru_cache(None)
def translated(p,c):
    out={}
    for i,j,z in p:
        for u in range(i+1):
            for v in range(j+1):
                key=u,v
                out[key]=out.get(key,0)+z*comb(i,u)*comb(j,v)*c**(i+j-u-v)
    return [k for k in out if out[k]]


def power(e):
    from math import isqrt
    n=-((-256*e)//1)
    whole,r=divmod(n,256)
    z=1<<(r+32*256)
    for _ in range(8):
        z=isqrt(z)
    return Q(z+1,1<<32)*Q(2)**whole


def nonzero(polys):
    fs=[R.from_dict({(i,j):z for i,j,z in p}) for p in polys]
    if len(fs)==1:
        assert fs[0]==x-y
        return
    f,g=fs
    r=f.resultant(g,1)
    assert r and r.degrees()[1]==0
    z=fmpz_poly([int(r[(i,0)]) for i in range(r.degrees()[0]+1)])
    for a in (0,-1,1):
        while z(a)==0:
            z=z//fmpz_poly([-a,1])
    assert not any(abs(i)>=2 for i,e in z.roots())


def audit(case,rows,records):
    B,par,L,H=case
    limits=[Q(L),Q(3),Q(H)]
    u=sum(1/(l-1) for l in limits[::2] if l)
    v=sum(1/(3*l-1) for l in limits[::2] if l)
    k=Q(29,2)+2*(par=='E')
    cuts={Q(11,9)}
    end=Q(11,9)
    for lo,hi,idx,rev in rows:
        a,b=Q(lo),Q(hi)
        assert a==end and a<b and not a<Q(5,3)<b
        end=b
        cuts.add(b)
        if b<=Q(5,3):
            lower=(9*b-11-4*(b-1)*u)/4
            assert lower>0 or idx==-1
            if idx==-1:
                assert lower<=0
                continue
            height=max(Q(B),k/(5-3*a),k/lower)
        else:
            height=max(Q(B),k/(3*b-5),4*k/(29-15*a))
        if idx==-2:
            for t in (a,b):
                assert height*((3*t-1)*v-abs(3*t-5))>Q(301,100)
            continue
        assert idx>=0
        for p in records[idx]:
            A=C=Q()
            loss=0
            for c,l in zip([1,0,-1],limits[::-1] if rev else limits):
                terms=translated(p,c)
                left=min(i+Q(j,3) for i,j in terms)
                if c and par=='A':
                    loss=max(loss,3*left)
                slope=(min(i+l*j for i,j in terms)-left)/(l-Q(1,3)) if l else Q()
                A+=left-slope/3
                C+=slope
            for t in (a,b):
                assert all(i+t*j<A+t*C for i,j,z in p)
                assert sum(abs(z)*power(height*(i-A+t*(j-C))+loss+(A+C)/1000)
                           for i,j,z in p)<1
    assert end==Q(29,15)
    return len(cuts)-1


def local():
    # r,s at one odd prime or the larger lower 2-adic endpoint.
    for s in range(1,101):
        for r in range(1,3*s+1):
            e=3*min(r,s)-r
            assert 0<=e<=2*min(r,s,e)
            if s>r:
                assert e>=1+r
            assert (3*s-r)*2<=(3*max(Q(1),Q(s,r))-1)*e
    # At the other even endpoint r=1 costs at most two missing powers.
    assert 3*1-1==2
    for r in range(2,101):
        for s in range((r+2)//3,101):
            for t in ([1] if s>1 else range(2,101)):
                ev=1+3*max(min(r,s),min(1,t))-(r+1)
                assert ev+1>=(r if s>r else 0)+int(t>1)


if __name__=='__main__':
    local()
    prior=json.loads(Path(__file__).with_name('same_direction.json').read_text())
    records=[]
    for group in (prior[4],prior[7]):
        for row in group['rows']:
            polys=[tuple(map(tuple,p[-1])) for p in row[2:] if p]
            nonzero(polys)
            records.append(polys)
    tests=json.loads(Path(__file__).with_name('endpoint_weights.json').read_text())
    assert [tuple(t['case']) for t in tests]==CASES
    n=sum(audit(case,t['rows'],records) for case,t in zip(CASES,tests))
    print("Local checks passed. Polynomial records:",len(records))
    print("Cases:",len(tests),"intervals:",n,"all passed")
