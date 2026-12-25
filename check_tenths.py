"""Exact additional certificates in TENTHS_BOUND.md. Run without -O."""
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd
from pathlib import Path
from check_strict_bound import source, verify, separate, local_order, upper_power
from check_cyclotomic import charts, bound, separate as separate_root

if not __debug__:
    raise RuntimeError("Enable assertions")


def read(name):
    return json.loads(Path(__file__).with_name(name).read_text())


def degrees():
    assert not [(c,k) for k in range(1,36) for c in range(7,277)
                if gcd(c,30)==1 and 100*k<13*c and 10*c<77*k]
    def allowed(c):
        return gcd(c,30)==1 and 6*((4*c+30)//31)<c
    pairs = [(a,b) for a in range(7,77) for b in range(7,a)
             if allowed(a) and allowed(b) and gcd(a,b)==1 and a*b%7==0
             and any(10*c>=77*((4*c+30)//31) for c in (a,b))]
    assert pairs == [(31,7),(49,31)]
    assert [(c,k) for c in range(7,277) for k in range(1,47)
            if gcd(c,30)==1 and 10*c==77*k] == [(77,10)]
    cases = [(d,k) for d in range(7,277) for k in range(1,47)
             if gcd(d,2310)==1 and 6*k<d and 10*d<=77*k]
    for lo,hi,L in [(7,276,Q(223,29)),(7,222,Q(169,22)),
                    (109,168,Q(137,18)),(109,126,Q(113,15)),(109,112,Q(109,15))]:
        assert max(Q(d,k) for d,k in cases if lo<=d<=hi)==L
    left = [(d,k) for d,k in cases if d<109]
    print('degree filter',len(set(d for d,k in cases)), 'to',
          len(set(d for d,k in left)), 'degrees and',len(left),'pairs',flush=True)
    print(left,flush=True)


@lru_cache(None)
def poly(name,idx):
    p = tuple(map(tuple,source(name)[idx]))
    assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
    assert len({(i,j) for i,j,c in p}) == len(p)
    return p


order = lru_cache(None)(local_order)
check_pair = lru_cache(None)(separate)


def mixed():
    full = [[29000,90000]]
    groups = [
        ([77,10,223,29,5352],full), ([77,10,169,22,4800],full),
        ([31,4,31,4,1848],[[29000,43300],[49700,50400],[56400,90000]]),
        ([31,4,7,1,930],[[29000,38400],[49400,50700],[61600,90000]]),
        ([77,10,137,18,3700],full), ([77,10,113,15,3375],full),
        ([77,10,109,15,3270],full)]
    data = read('mixed_tenths.json')
    assert len(data)==len(groups)
    for (params,targets,blocks),(expected,intervals) in zip(data,groups):
        assert params==expected and targets==intervals and len(blocks)==len(intervals)
        u,e,v,f,bits = expected
        peak = Q()
        for (start,stop),rows in zip(intervals,blocks):
            end = start
            for lo,hi,a,b,mods in rows:
                assert type(lo)==type(hi)==int and lo==end<hi<=stop
                end = hi
                pair = []
                for n,m,name,idx in (a,b):
                    assert type(n)==type(m)==type(idx)==int and idx>=0
                    p = poly(name,idx)
                    assert 0<n<=e*order(p,Q(u,e),1)
                    assert 0<m<=f*order(p,Q(v,f),-1)
                    W = Q(n,u)+Q(m,v)
                    for t in (Q(lo,100000),Q(hi,100000)):
                        value = Q()
                        for i,j,c in p:
                            delta = t*i + (1-t)*j - W
                            assert delta<0
                            exponent = max(bits*delta+Q(51,50)*W,-abs(c).bit_length()-50)
                            value += abs(c)*upper_power(exponent)
                        assert value<1
                        peak = max(value,peak)
                    pair.append(p)
                check_pair(*pair,tuple(mods))
            assert end==stop
        print('weights',Q(u,e),Q(v,f),'bits',bits,'rows',sum(map(len,blocks)),
              'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


def seventh():
    rows = read('seventh_root.json')
    ranges = [(38400,41882),(44462,44532),(55414,55590),(58085,61600)]
    count = 0
    for start,stop in ranges:
        while start<stop:
            lo,hi,ell,n,m,polys = rows[count]
            assert all(type(k)==int for k in (lo,hi,ell,n,m))
            assert start==lo<hi<=stop and min(n,m)>0 and polys and ell in (3,5,7,11,13)
            for p in polys:
                charts(p,[1]*7,n,m,7,31,4,7,7)
            W = Q(n,31)+Q(m,49)
            peak = max(bound(p,W,t,930,7) for t in (lo,hi) for p in polys)
            assert peak<1
            print('root',lo,hi,ell,n,m,len(polys),separate_root(polys,ell,7),flush=True)
            count += 1
            start = hi
    assert count==len(rows)


if __name__ == '__main__':
    degrees()
    seventh()
    mixed()
    verify(77,10,6648)
