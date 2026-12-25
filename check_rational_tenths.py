"""Denominator losses and nonzero resultants for RATIONAL_TENTHS.md."""
import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from flint import nmod_poly
from check_strict_bound import source, local_order

if not __debug__:
    raise RuntimeError("Enable assertions")

BITS = 600000
DEN = 13000
ELL = 1000003


def check():
    assert all(ELL%d for d in range(2,isqrt(ELL)+1))
    path = Path(__file__).with_name('reuse_77_6648.json')
    rows = [
        [10000,25969,[80,'win_12000_6_0.json',1],[120,'win_368_31_0.json',1],[]],
        [25969,29000,[300,'win_368_31_0.json',3],[300,'win_368_31_0.json',2],[]]
    ] + json.loads(path.read_text())
    end = 10000
    limit = 0
    margin = BITS
    maxbits = 0
    for lo,hi,a,b,_ in rows:
        assert type(lo)==type(hi)==int and end==lo<hi<=90000
        end = hi
        pair = []
        for n,name,idx in (a,b):
            assert type(n)==type(idx)==int and n>0 and idx>=0
            p = tuple(map(tuple,source(name)[idx]))
            assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
            assert len({(i,j) for i,j,c in p})==len(p)
            for sign in (-1,1):
                assert n<=10*local_order(p,Q(77,10),sign)
            J = max(j for i,j,c in p)
            assert J>0
            height = sum(abs(c) for i,j,c in p).bit_length()
            for i,j,c in p:
                weighted = 100000*j+max(lo*(i-j),hi*(i-j))
                gap = Q(2*n,77)-Q(weighted,100000)-Q(J,DEN)
                cost = abs(c).bit_length()+len(p).bit_length()
                slack = BITS*gap - cost - Q(4*n,77) - Q(n,10)
                assert slack>0,(lo,name,slack)
                margin = min(margin,slack)
            coeff = [0]*(J+1)
            for i,j,c in p:
                coeff[j] = (coeff[j]+c*pow(123,i,ELL))%ELL
            F = nmod_poly(coeff,ELL)
            assert F.degree()==J
            pair.append((J,height,F))
        (I,r,F),(J,s,G) = pair
        assert F.gcd(G).degree()==0
        L = I*s+J*r
        assert 100000*L<=BITS*lo,(lo,L)
        maxbits = max(maxbits,L)
        limit = max(limit,-((-100000*L)//lo))
    assert end==90000
    print('rows',len(rows),'bits',BITS,'denominator exponent',Q(1,DEN))
    print('minimum slack at least',int(margin),'bits')
    print('resultant bound max',maxbits,'bits, scaled threshold',limit)


if __name__ == '__main__':
    check()
