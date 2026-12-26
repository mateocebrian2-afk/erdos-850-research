"""Verify the certificates in SAME_DIRECTION.md. Python 3 and python-flint."""
from fractions import Fraction as Q
import json
from pathlib import Path
from check_seven import separate, upper_power
from check_extreme_positions import support


if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [
    ('RRB', '3', '3', 10000, 11667),
    ('RBR', '3', '3', 10000, 11667),
    ('RRB', '3', '3', 25500, 30010),
    ('RHB', '3', '13/3', 11666, 25500),
    ('RBH', '3', '13/3', 11666, 25500),
    ('HRB', '3', '13/3', 11666, 25500),
    ('HHB', '3', '7', 10000, 30010),
    ('HBH', '3', '8', 10000, 30010),
    ('FFB', '3', '13/4', 10000, 35010),
    ('FBF', '3', '10/3', 10000, 35010),
    ('HHB', '0', '17/5', 10000, 30010),
    ('HBH', '0', '17/5', 10000, 30010),
    ('FFX', '3', '3', 16250, 30010),
    ('FXF', '3', '3', 16900, 30010),
    ('RFF', '3', '3', 14300, 30010),
    ('FRF', '3', '3', 13750, 30010),
]


def slopes(pattern,K,L):
    ordinary = (Q(3),Q(3)) if 'H' in pattern else (K,L)
    table = {'B':ordinary, 'R':(Q(3),0), 'F':(0,L), 'X':(0,0), 'H':(K,L)}
    return [table[tag] for tag in pattern]


def check_one(poly,limits,lo,hi):
    n,m,terms = poly
    assert type(n)==type(m)==int and min(n,m)>0
    p = tuple(map(tuple,terms))
    assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
    assert len({(i,j) for i,j,c in p})==len(p)
    A = C = Q()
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
    # Two active rise-only positions. Only endpoints can overlap at 2.
    loss = min(n,m)
    if limits==[(0,3),(0,3),(0,0)]:
        loss = 0
    if limits==[(0,3),(0,0),(0,3)]:
        loss = Q(m,3)
    cost = loss+(A+C)/1000
    peak = Q()
    for t in (Q(lo,10000),Q(hi,10000)):
        total = Q()
        for i,j,c in p:
            delta = i-A+t*(j-C)
            assert delta<0
            exponent = max(27*delta+cost,-abs(c).bit_length()-50)
            total += abs(c)*upper_power(exponent)
        assert total<1,(lo,hi,n,m,float(total))
        peak = max(peak,total)
    return p,peak


def verify(case,group):
    assert group['parameters']==list(case)
    pattern,K,L,start,stop = case
    K,L = Q(K),Q(L)
    limits = slopes(pattern,K,L)
    assert len(limits)==3 and 32000<2**27
    assert all(v==0 or v>1 for row in limits for v in row)
    least = min(l for k,l in limits if l)
    assert least<=4
    end = start
    peak = Q()
    pairs = 0
    for lo,hi,f,g in group['rows']:
        assert type(lo)==type(hi)==int and end==lo<hi
        end = hi
        p,v = check_one(f,limits,lo,hi)
        peak = max(peak,v)
        if g is None:
            assert sorted(p)==[(0,1,-1),(1,0,1)]
        else:
            q,w = check_one(g,limits,lo,hi)
            peak = max(peak,w)
            separate(p,q)
            pairs += 1
    assert end==stop
    print(pattern,'K',K,'L',L,'interval',start,stop,'rows',len(group['rows']),
          'resultants',pairs,'upper bound',(peak*1000).__ceil__(),'/ 1000',flush=True)


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('same_direction.json').read_text())
    assert len(data)==len(CASES)
    for case,group in zip(CASES,data):
        verify(case,group)
