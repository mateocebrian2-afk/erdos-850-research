"""Exact simultaneous endpoint bounds. Requires the #850 repository and python-flint."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
from check_seven import upper_power, separate
from check_extreme_positions import support

if not __debug__:
    raise RuntimeError("Enable assertions")

# 0 means no upper limit on the second endpoint. E means even N.
CASES = [
    (27,'A','9/2','0'), (27,'A','13/2','37/4'), (27,'A','7','9'),
    (27,'A','15/2','35/4'), (27,'A','8','26/3'), (27,'A','42/5','42/5'),
    (64,'A','14/3','0'), (64,'A','6','21/2'), (64,'A','7','10'), (64,'A','8','19/2'),
    (64,'A','26/3','26/3'), (128,'A','19/4','0'), (128,'A','6','11'), (128,'A','7','21/2'),
    (128,'A','9','9'), (27,'E','24/5','0'), (27,'E','6','11'),
    (27,'E','7','10'), (27,'E','9','9'),
]
data = json.loads(Path(__file__).with_name('same_direction.json').read_text())
pairs = []
for group in [4,7]:
    for _,_,p,q in data[group]['rows']:
        pairs.append(tuple(tuple(map(tuple,f[2])) for f in [p,q] if f))


def cap(case,a,b):
    B,par,L,H = case
    u = sum(1/(Q(l)-1) for l in [L,H] if Q(l))
    assert 0<u<1 and a<=b and (b<=Q(5,3) or a>=Q(5,3))
    c = Q(33 if par=='E' else 29,2)
    if b<=Q(5,3):
        return min(Q(1,B),(5-3*a)/c,((9*b-11)/4-u*(b-1))/c)
    return min(Q(1,B),(3*b-5)/c,(29-15*a)/(4*c))


@lru_cache(None)
def weights(p,L,H,par):
    A=C=Q()
    loss=0
    for i,l in zip([-1,0,1],[Q(L),Q(3),Q(H)]):
        s=support(p,i)
        n=min(3*x+y for x,y in s)
        if i and par!='E':
            loss=max(loss,n)
        if l:
            m=min(x+l*y for x,y in s)
            h=(3*m-n)/(3*l-1)
        else:
            h=Q()
        g=(n-h)/3
        assert g>=0 and h>=0 and 3*g+h==n
        A+=g
        C+=h
    return A,C,loss+(A+C)/1000


def bound(p,L,H,par,a,b,z):
    A,C,loss=weights(p,L,H,par)
    peak=Q()
    for t in (a,b):
        total=Q()
        for i,j,c in p:
            delta=i-A+t*(j-C)
            assert delta<0
            e=max(delta/z+loss,-abs(c).bit_length()-70)
            total+=abs(c)*upper_power(e)
        assert total<1
        peak=max(peak,total)
    return peak


def harmonic(case,a,b,z):
    S=sum(1/(3*Q(l)-1) for l in case[2:] if Q(l))
    return all((3*t-1)*S>abs(3*t-5)+Q(301,100)*z for t in (a,b))


def proof(case,rows):
    B,par,L,H=case
    last=Q(11,9)
    peak=Q()
    for lo,hi,idx,rev in rows:
        a,b=Q(lo),Q(hi)
        assert last==a<b and rev in (0,1)
        last=b
        z=cap(case,a,b)
        if idx==-1:
            assert z<=0
            continue
        if idx==-2:
            assert z>0 and harmonic(case,a,b,z)
            continue
        assert z>0 and 0<=idx<len(pairs)
        ll,hh=(H,L) if rev else (L,H)
        for p in pairs[idx]:
            peak=max(peak,bound(p,ll,hh,par,a,b,z))
    assert last==Q(29,15)
    print(*case,'intervals',len(rows),'bound <=', (10000*peak).__ceil__(),'/ 10000')


def constants():
    assert 2**29 < 25000**2 and 2**33 < 100000**2
    assert 2**(29*1000+2)<25000**2000
    assert 2**(33*1000+2)<100000**2000
    assert (2**27-1)**1000*2 > (2**27+1)**1000
    assert Q(243,100)**3/(2*Q(3,4))<10
    assert Q(2002,1000)**3/(2*Q(9999,10000))<Q(41,10)
    assert Q(100000,1)/Q(41,10)>0 and (Q(100000,1)/Q(41,10))**2>2**29
    assert (1-Q(1,40000))**3>Q(9999,10000)
    assert 25001*2**54>40000**3


if __name__=='__main__':
    constants()
    for pair in pairs:
        for p in pair:
            assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
            assert len({(i,j) for i,j,c in p})==len(p)
        if len(pair)==1:
            assert sorted(pair[0])==[(0,1,-1),(1,0,1)]
        else:
            separate(*pair)
    print('Constant checks and',len(pairs),'polynomial records OK')
    certs=json.loads(Path(__file__).with_name('endpoint_weights.json').read_text())
    assert [tuple(c['case']) for c in certs]==CASES
    for case,cert in zip(CASES,certs):
        proof(case,cert['rows'])
