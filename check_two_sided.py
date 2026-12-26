"""Verify the certificates in TWO_SIDED.md. Python 3 and python-flint."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
from check_seven import coefficients, Poly, separate, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [
    ('4','4',27,'1/8'), ('3','5',27,'1/10'), ('2','7',27,'1/10'),
    ('4','4',64,'1/5'), ('5','4',48,'0'), ('5','4',64,'1/40'),
    ('3','6',100,'0'), ('33/8','33/8',27,'0'),
    ('21/5','21/5',64,'0'), ('17/4','17/4',128,'0')
]


@lru_cache(None)
def support(p,shift):
    # Evaluate F(T-shift,U-shift) by univariate translation twice.
    _,_,parts = coefficients(p)
    T = Poly([-shift,1])
    rows = [f(T) for f in parts]
    result = []
    for i in range(1+max(f.degree() for f in rows)):
        row = Poly([f[i] for f in rows])(T)
        result.extend((i,j) for j,c in enumerate(row.coeffs()) if c)
    assert result
    return tuple(result)


def check_one(poly,K,L,d,B,lo,hi):
    n,m,terms = poly
    assert type(n)==type(m)==int and min(n,m)>0
    p = tuple(map(tuple,terms))
    assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
    assert len({(i,j) for i,j,c in p})==len(p)
    a = (L*n-m)/(K*L-1)
    b = (K*m-n)/(K*L-1)
    assert min(a,b)>=0 and K*a+b==n and a+L*b==m
    for shift in (-1,0,1):
        for i,j in support(p,shift):
            assert K*i+j>=n and i+L*j>=m
    # (1-N^-2)^1000 >= 1-1000 N^-2 > 1/2.
    assert 2000<2**(2*B)
    cost = min(n,m)+(a+b)/1000
    peak = Q()
    for t in (Q(lo,10000),Q(hi,10000)):
        total = Q()
        for i,j,c in p:
            delta = i-3*a+t*(j-3*b)+d*max(a,b)
            assert delta<0
            exponent = max(B*delta+cost,-abs(c).bit_length()-50)
            total += abs(c)*upper_power(exponent)
        assert total<1,(lo,hi,n,m,float(total))
        peak = max(peak,total)
    return p,peak


def nonzero(p):
    # Test the single-polynomial witnesses by literal coefficient equality.
    from flint import fmpz_mpoly_ctx
    ring = fmpz_mpoly_ctx.get(('x','y'))
    x,y = ring.gens()
    F = ring.from_dict({(i,j):c for i,j,c in p})
    assert F in ((x-y)**3, (x-y)**5*y*(y-1)*(y+1))


def verify(case,group):
    assert group['parameters']==list(case)
    K,L,B,d = case
    K,L,d = Q(K),Q(L),Q(d)
    assert min(K,L)>1 and d>=0
    end = 10000
    peak = Q()
    pairs = 0
    for lo,hi,f,g in group['rows']:
        assert type(lo)==type(hi)==int and end==lo<hi
        end = hi
        p,v = check_one(f,K,L,d,B,lo,hi)
        peak = max(peak,v)
        if g is None:
            nonzero(p)
        else:
            q,w = check_one(g,K,L,d,B,lo,hi)
            peak = max(peak,w)
            separate(p,q)
            pairs += 1
    assert end>=10000*(L+d)
    print('K',K,'L',L,'bits',B,'d',d,'rows',len(group['rows']),
          'resultants',pairs,'upper bound',(peak*1000).__ceil__(),'/ 1000',flush=True)


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('two_sided.json').read_text())
    assert len(data)==len(CASES)
    for case,group in zip(CASES,data):
        verify(case,group)
