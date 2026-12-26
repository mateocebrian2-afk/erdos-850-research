"""Verify the certificates in EXTREME_POSITIONS.md. Python 3 and python-flint."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
from check_seven import coefficients, Poly, separate, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [
    ('RBF', '3', '3', 27, '1/50'),
    ('BRF', '3', '3', 27, '1/50'),
    ('RFB', '3', '3', 27, '1/50'),
    ('RBF', '2', '4', 27, '1/20'),
    ('BRF', '2', '4', 27, '1/20'),
    ('RFB', '2', '4', 27, '1/20'),
    ('BXB', '5/2', '5/2', 27, '1/40'),
    ('RBR', '5/2', '5/2', 27, '1/40'),
    ('FFB', '5/2', '5/2', 27, '1/40'),
    ('FBF', '5/2', '5/2', 27, '1/40'),
    ('RRB', '5/2', '5/2', 27, '1/200'),
    ('BXB', '2', '3', 27, '1/20'),
    ('HBB', '10', '10', 27, '0'),
    ('BHB', '10', '10', 27, '0'),
    ('HBB', '5', '0', 27, '0'),
    ('BHB', '5', '0', 27, '0'),
    ('HBB', '0', '7', 27, '0'),
    ('BHB', '0', '7', 27, '0'),
    ('HBB', '6', '0', 40, '0'),
    ('BHB', '6', '0', 40, '0'),
    ('HBB', '0', '8', 40, '0'),
    ('BHB', '0', '8', 40, '0'),
    ('HBB', '12', '12', 64, '0'),
    ('BHB', '12', '12', 64, '0'),
]


def slopes(pattern,K,L):
    ordinary = (Q(3),Q(3)) if 'H' in pattern else (K,L)
    table = {'B':ordinary, 'R':(K,0), 'F':(0,L), 'X':(0,0), 'H':(K,L)}
    return [table[tag] for tag in pattern]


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


def check_one(poly,limits,d,B,lo,hi):
    n,m,terms = poly
    assert type(n)==type(m)==int and min(n,m)>0
    p = tuple(map(tuple,terms))
    assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
    assert len({(i,j) for i,j,c in p})==len(p)
    A = C = H = Q()
    for shift,(K,L) in zip((-1,0,1),limits):
        if K and L:
            a = (L*n-m)/(K*L-1)
            b = (K*m-n)/(K*L-1)
        else:
            a = n/K if K else Q()
            b = m/L if L else Q()
        assert a>=0 and b>=0 and (not K or K*a+b==n) and (not L or a+L*b==m)
        assert (not K or a<=m) and (not L or b<=n)
        for i,j in support(p,shift):
            assert (not K or K*i+j>=n) and (not L or i+L*j>=m)
        A += a
        C += b
        H = max(H,a,b)
    cost = min(n,m)+(A+C)/1000
    peak = Q()
    for t in (Q(lo,10000),Q(hi,10000)):
        total = Q()
        for i,j,c in p:
            delta = i-A+t*(j-C)+d*H
            assert delta<0
            exponent = max(B*delta+cost,-abs(c).bit_length()-50)
            total += abs(c)*upper_power(exponent)
        assert total<1,(lo,hi,n,m,float(total))
        peak = max(peak,total)
    return p,peak


def verify(case,group):
    assert group['parameters']==list(case)
    pattern,K,L,B,d = case
    K,L,d = Q(K),Q(L),Q(d)
    limits = slopes(pattern,K,L)
    assert len(limits)==3 and d>=0 and 32000<2**B
    assert all(v==0 or v>1 for row in limits for v in row)
    least = min(l for k,l in limits if l)
    assert least<=4
    end = 10000
    peak = Q()
    pairs = 0
    for lo,hi,f,g in group['rows']:
        assert type(lo)==type(hi)==int and end==lo<hi
        end = hi
        p,v = check_one(f,limits,d,B,lo,hi)
        peak = max(peak,v)
        if g is None:
            assert sorted(p)==[(0,1,-1),(1,0,1)]
        else:
            q,w = check_one(g,limits,d,B,lo,hi)
            peak = max(peak,w)
            separate(p,q)
            pairs += 1
    assert end>=10000*(least+d+Q(1,1000))
    print(pattern,'K',K,'L',L,'bits',B,'d',d,'rows',len(group['rows']),
          'resultants',pairs,'upper bound',(peak*1000).__ceil__(),'/ 1000',flush=True)


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('extreme_positions.json').read_text())
    assert len(data)==len(CASES)
    for case,group in zip(CASES,data):
        verify(case,group)
