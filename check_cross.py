"""Verify the entire large-range certificate using exact arithmetic. Keep assertions on."""
from fractions import Fraction as F
from functools import lru_cache
import json
from math import comb, isqrt
from pathlib import Path
import sympy as s

if not __debug__:
    raise RuntimeError('Assertions required')
z,y = s.symbols('z y')
data = json.loads(Path(__file__).with_name('cross_orders.json').read_text())
polys = data['polynomials']
assert [c[:3] for c in data['cases']] == [
    [9,36,0], [15,60,0], [18,132,0], [19,360,0], [19,480,1]]
for p in polys:
    assert p and all(type(i)==type(j)==type(a)==int and min(i,j)>=0 and a for i,j,a in p)
    assert len({(i,j) for i,j,a in p}) == len(p)
    assert len({(i+j)%2 for i,j,a in p}) == 1


@lru_cache(None)
def order(idx,L):
    # Expand (1-A)^m P(2A-1,(1-R)/(1-A)) in A and R.
    p = polys[idx]
    m = max(j for i,j,a in p)
    coeff = {}
    for i,j,c in p:
        for u in range(i+1):
            left = c * comb(i,u) * 2**u * (-1)**(i-u)
            for v in range(m-j+1):
                both = left * comb(m-j,v) * (-1)**v
                for b in range(j+1):
                    key = (u+v,b)
                    coeff[key] = coeff.get(key,0) + both*comb(j,b)*(-1)**b
    return min(3*a+L*b for (a,b),c in coeff.items() if c)


@lru_cache(None)
def factor(r):
    # An upper bound for 2^(r/64), rounded up at 16 binary places.
    x = 1 << (r+16*64)
    for _ in range(6):
        x = isqrt(x)
    assert (x+1)**64 > 1 << (r+16*64)
    return F(x+1, 1 << 16)


def exp_upper(t):
    k = -((-64*t)//1)
    whole,r = divmod(k,64)
    return F(2)**whole * factor(r)


def size(idx,N,L,B,loss,t):
    total = F()
    for i,j,c in polys[idx]:
        exponent = t*i+(1-t)*j-F(2*N,L)
        assert exponent < 0
        total += abs(c)*exp_upper(B*exponent + F(3*N,L) + loss*F(N,3))
    assert total < 1, (idx,total)
    return total


@lru_cache(None)
def disjoint(i,j):
    def poly(k):
        return s.Poly.from_dict({(b,a):c for a,b,c in polys[k]},(y,z),domain=s.ZZ)
    r = poly(i).resultant(poly(j))
    assert not r.is_zero and r.gens == (z,)
    for h in (0,1,-1):
        while r.eval(h)==0:
            r = r.exquo(s.Poly(z-h,z,domain=s.ZZ))
    if r.degree() == 0:
        return
    # A single prime with no residue root suffices. Otherwise check the
    # rational linear factors over Q after stripping the three trivial roots.
    for prime in s.primerange(2,180):
        coeffs = [int(a)%prime for a in r.all_coeffs()]
        for x in range(prime):
            v = 0
            for a in coeffs:
                v = (v*x+a)%prime
            if v == 0:
                break
        else:
            return
    assert not any(h.is_Integer and h>=2 for h in r.ground_roots())


used = set()
for L,B,loss,rows in data['cases']:
    assert F(3,L)-(1+F(6,L))/B >= F(1,10)
    end = 1000
    peak = F()
    for lo,hi,p,q in rows:
        assert 0<=lo<=end<hi<=10000
        end = hi
        for N,idx in (p,q):
            assert 0 <= idx < len(polys) and 0 < N <= order(idx,L)
            used.add(idx)
            for t in (F(lo,10000),F(hi,10000)):
                peak = max(peak,size(idx,N,L,B,loss,t))
        disjoint(p[1],q[1])
    assert end >= 9000
    print('L',L,'bits',B,'intervals',len(rows),
          'normalized bound below',(peak*1000).__ceil__(),'/ 1000',flush=True)
assert len(used)==len(polys)
print('Verified',len(used),'polynomials and',disjoint.cache_info().misses,'distinct ordered pairs')
