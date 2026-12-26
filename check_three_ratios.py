"""Simultaneous denominator and multiplicity bounds, see THREE_RATIOS.md."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb
from pathlib import Path
from check_seven import coefficients, Poly, separate, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")

# Increase limit, exponent of N allowed for D and E separately (thousandths), log2 N.
CASES = [(4,900,1500,27), (6,700,1400,27), (8,500,1500,27),
         (10,300,1300,27), (12,100,500,27), (12,200,1000,50),
         (13,40,200,27), (14,2,10,27), (14,70,400,64),
         (16,30,200,128), (18,5,40,512)]


@lru_cache(None)
def check_charts(p,L,k):
    assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
    assert len({(i,j) for i,j,c in p})==len(p)
    _,J,parts = coefficients(p)
    assert J>0
    T = Poly([0,1])
    for offset in (-1,0,1):
        # X_offset=T, N=T-offset. Q is the product of the other entries.
        Z = T-offset
        Q0 = Poly([1])
        for h in (-1,0,1):
            if h!=offset:
                Q0 *= Z+h
        terms = [f(Z)*Q0**(J-j) for j,f in enumerate(parts)]
        for s in range(k):
            a = sum((terms[j]*comb(j,s)*(-1)**(j-s) for j in range(s,J+1)),Poly([]))
            assert all(a[r]==0 for r in range(L*(k-s)))
    return J


def verify(case,data):
    L,a,b,B = case
    assert data['parameters']==list(case)
    A,C = Q(a,1000),Q(b,1000)
    low = 2-A-Q(1,B)
    high = L+(C+Q(1,B))/3
    assert 0<low<high
    polys = [tuple(map(tuple,p)) for p in data['polynomials']]
    peak = Q()
    used = set()
    end = None
    for lo,hi,pair1,pair2 in data['rows']:
        assert type(lo)==type(hi)==int and lo<hi
        assert (lo<=10000*low if end is None else lo==end)
        end = hi
        pair = []
        for n,idx in (pair1,pair2):
            assert type(n)==type(idx)==int and n>0 and n%L==0 and 0<=idx<len(polys)
            used.add(idx)
            p = polys[idx]
            k = n//L
            J = check_charts(p,L,k)
            penalty = max(A*(J-k), C*k)
            for u in (Q(lo,10000),Q(hi,10000)):
                total = Q()
                for i,j,c in p:
                    delta = i-2*j+(j-3*k)*u+penalty
                    assert delta<0
                    total += abs(c)*upper_power(B*delta+J+k)
                assert total<1
                peak = max(peak,total)
            pair.append(p)
        separate(*pair)
    assert end>=10000*high and len(used)==len(polys)
    print('L',L,'alpha',A,'beta',C,'bits',B,'rows',len(data['rows']),
          'polynomials',len(polys),'upper bound',(peak*1000).__ceil__(),'/ 1000',flush=True)


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('three_ratios.json').read_text())
    assert len(CASES)==len(data)
    for case,group in zip(CASES,data):
        verify(case,group)
