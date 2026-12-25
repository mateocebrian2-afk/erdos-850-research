"""Exact verifier for SEVEN.md. Requires python-flint. Run without -O."""
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
from flint import fmpz, fmpz_poly as Poly

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [(3,3,36,0), (5,5,60,0), (7,6,133,0), (7,7,273,0), (7,7,650,1)]
assert 256**50 < 2**51 * 127**50


@lru_cache(None)
def coefficients(p):
    """Coefficients of H^j as integer polynomials in Z."""
    I = max(i for i,j,c in p)
    J = max(j for i,j,c in p)
    values = {(i,j):c for i,j,c in p}
    return I, J, [Poly([values.get((i,j),0) for i in range(I+1)]) for j in range(J+1)]


def local_order(p,L,sign):
    # Clear (1-A)^J after Z=sign*(2A-1), H=sign*(1-S)/(1-A).
    _,J,parts = coefficients(p)
    powers = [f(Poly([-sign,2*sign])) * Poly([1,-1])**(J-j) * sign**j
              for j,f in enumerate(parts)]
    order = None
    for s in range(J+1):
        a = sum((powers[j] * ((-1)**s*comb(j,s)) for j in range(s,J+1)), Poly([]))
        if a:
            r = next(i for i in range(a.degree()+1) if a[i])
            v = r + L*s
            order = v if order is None else min(order,v)
    return order


@lru_cache(None)
def fractional_part(r):
    # Bound 2^(r/64) from above using six integer square roots.
    k = 1 << (r+64*16)
    for _ in range(6):
        k = isqrt(k)
    assert (k+1)**64 > 1 << (r+64*16)
    return Q(k+1, 1<<16)


def upper_power(e):
    whole, r = divmod(-((-64*e)//1),64)
    return Q(2)**whole * fractional_part(r)


def size(p,L,M,B,loss,n,m,t):
    w = Q(n,L)+Q(m,M)
    penalty = Q(51,50)*w + loss*max(n,m)
    total = Q()
    for i,j,c in p:
        delta = t*i+(1-t)*j-w
        assert delta < 0
        total += abs(c)*upper_power(B*delta+penalty)
    assert total < 1
    return total


def resultant(p,q):
    # The Sylvester determinant in H has Z-degree at most D.
    I,J,f = coefficients(p)
    K,T,g = coefficients(q)
    D = I*T+K*J
    assert min(J,T)>0
    start = 2
    for _ in range(I+K+1):
        if all(f[J](x) and g[T](x) for x in range(start,start+D+1)):
            break
        start += D+1
    else:
        raise ArithmeticError("no interpolation interval")
    values = []
    for x in range(start,start+D+1):
        a = Poly([v(x) for v in f])
        b = Poly([v(x) for v in g])
        assert a.degree()==J and b.degree()==T
        values.append(a.resultant(b))
    newton = []
    den = fmpz(1)
    for k in range(D+1):
        assert values[0] % den == 0
        newton.append(values[0]//den)
        values = [b-a for a,b in zip(values,values[1:])]
        den *= k+1
    res = Poly([])
    for k in range(D,-1,-1):
        res = res*Poly([-start-k,1])+newton[k]
    return res


@lru_cache(None)
def separate(p,q):
    r = resultant(p,q)
    assert r
    for h in (0,1,-1):
        while r(h)==0:
            f = Poly([-h,1])
            r,rem = divmod(r,f)
            assert not rem
    for l in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107):
        if all(r(t)%l for t in range(l)):
            return
    assert not any(abs(x)>=2 for x,e in r.roots())


def verify(L,M,B,loss):
    path = Path(__file__).with_name(f'seven_{B}.json')
    data = json.loads(path.read_text())
    assert data['parameters'] == [L,M,B,loss]
    assert Q(1,L)-(1+Q(2,L))/B >= Q(1,10) and Q(B-2,L)-1 >= 7
    polys = [tuple(map(tuple,p)) for p in data['polynomials']]
    for p in polys:
        assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
        assert len({(i,j) for i,j,c in p}) == len(p)
    end,peak,used = 10000,Q(),set()
    for lo,hi,a,b in data['rows']:
        assert 0<=lo<=end<hi<=100000
        end = hi
        for n,m,idx in (a,b):
            assert all(type(v)==int for v in (n,m,idx,lo,hi))
            assert 0<=idx<len(polys)
            used.add(idx)
            p = polys[idx]
            assert 0<n<=local_order(p,L,1)
            assert 0<m<=local_order(p,M,-1)
            for x in (lo,hi):
                peak=max(peak,size(p,L,M,B,loss,n,m,Q(x,100000)))
        separate(polys[a[2]],polys[b[2]])
    assert end>=90000 and len(used)==len(polys)
    print("bits",B,"polynomials",len(polys),"intervals",len(data['rows']),
          "bound below",(1000*peak).__ceil__(),"/ 1000",flush=True)


if __name__ == '__main__':
    for args in CASES:
        verify(*args)
    print("All five ranges verified")
