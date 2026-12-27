"""Exact verifier for BOTH_ENDPOINTS.md. Run without -O.
Uses Python 3 and python-flint. Keep both_endpoints.json beside this script.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path
from flint import fmpz, fmpz_poly as Poly, fmpz_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

ctx = fmpz_mpoly_ctx.get(('x', 'y'))
X, Y = ctx.gens()


@lru_cache(None)
def fractional_part(r):
    # Upper bound for 2^(r/1024), verified by integer exponentiation.
    k = 1 << (r + 1024*18)
    for _ in range(10):
        k = isqrt(k)
    assert (k+1)**1024 > 1 << (r + 1024*18)
    return Q(k+1, 1 << 18)


def upper_power(e):
    whole, r = divmod(-((-1024*e)//1), 1024)
    return Q(2)**whole * fractional_part(r)


def coefficients(p):
    """Coefficients of Y^j as integer polynomials in X."""
    values = {(int(i),int(j)):c for (i,j),c in p.to_dict().items()}
    I, J = map(max, zip(*values))
    return I, J, [Poly([values.get((i,j),0) for i in range(I+1)]) for j in range(J+1)]


def resultant(p, q, t):
    # Every monomial of the Sylvester determinant consists of T coefficients
    # of p and J of q with coefficient indices summing to J*T. We use both
    # upper bounds for degree and lower bounds for vanishing at Taylor points.
    # The latter are valid after translating Y as the resultant is unchanged.
    I, J, f = coefficients(p)
    K, T, g = coefficients(q)
    assert min(J,T)>0

    def bound(a, b, slope, extremum):
        h, k = slope.numerator, slope.denominator
        def weight(poly):
            return int(extremum(i*k+j*h for i,j in poly.to_dict()))
        return Q(T*weight(a)+J*weight(b)-h*J*T,k)

    D = min(I*T+K*J, bound(p,q,t,max).__floor__())
    factors = []
    for z in (0, 1, 2):
        a,b = p.compose(X+z,Y+z), q.compose(X+z,Y+z)
        wide = bound(a,b,Q(2,5),min)
        if z==0:
            # Beyond the baseline at slope 2/5, each selected entry
            # of W-index j pays a convex surcharge. Sort the row shifts.
            def bonus(a):
                return min(int(i+3*j) for i,j in a.to_dict())-Q(min(int(5*i+2*j) for i,j in a.to_dict()),5)
            extra = min(bonus(a),bonus(b))
            shifts = sorted(list(range(T))+list(range(J)))
            wide += sum(max(0,extra-Q(13*(k-h),5)) for k,h in enumerate(shifts))
        low = max(0, wide.__ceil__())
        factors.append((z,low))
        D -= low
    assert D>=0
    start = 3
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
        y = a.resultant(b)
        for z, low in factors:
            y, rem = divmod(y, fmpz(x-z)**low)
            assert not rem
        values.append(y)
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


def separate(a, b, t):
    # Remove only factors proved nonzero in the mathematical argument.
    for h in (X, X-1, X-2, Y, Y-1, Y-2, X-Y, X**3-Y):
        while a%h==0 and b%h==0:
            a, b = a//h, b//h
    assert a and b
    if a.is_constant() or b.is_constant():
        return
    r = resultant(a,b,t)
    assert r
    for z in (0, 1, 2):
        while r(z)==0:
            r, rem = divmod(r,Poly([-z,1]))
            assert not rem
    for ell in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107):
        if all(r(j)%ell for j in range(ell)):
            return
    assert not any(abs(x)>=3 for x,e in r.roots())



def check_one(record, B, k, lo, hi):
    n, m, a, terms = record
    assert type(n)==type(m)==type(a)==int and min(n,m,a)>0
    assert terms and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in terms)
    assert len({(i,j) for i,j,c in terms})==len(terms)
    poly = ctx.from_dict({(i,j):c for i,j,c in terms})
    assert all(5*i+2*j>=n and i+3*j>=m for i,j,c in terms)
    if not k:
        a = Q(2*n,5)
    assert 2*n<=5*a and 2*a<=n
    for z in (1, 2):
        shifted = poly.compose(X+z,Y+z)
        assert shifted and all(5*i+2*j>=n and int(2*i+j)>=a for i,j in shifted.to_dict())
    u, v = Q(3*n-2*m,13), Q(5*m-n,13)
    assert min(u,v)>=0 and 5*u+2*v==n and u+3*v==m
    R = u+a-k*(Q(5*a,2)-n)
    H = max(Q(a,2),u+v)
    peak = Q()
    for t in (Q(lo,10000),Q(hi,10000)):
        total = Q()
        for i,j,c in terms:
            delta = i-R + t*(j-v)
            assert delta<0
            exponent = max(B*delta+H+Q(a,1000), -abs(c).bit_length()-100)
            total += abs(c)*upper_power(exponent)
        assert total<1, (lo,hi,float(total))
        peak = max(peak,total)
    return poly, peak


def verify():
    data = json.loads(Path(__file__).with_name("both_endpoints.json").read_text())
    assert len(data)==4
    for (B,k),rows in zip([(22,Q(1,12)),(26,Q(1,8)),(34,Q(1,6)),(56,Q(0))],data):
        end,peak=10000,Q()
        for lo,hi,r,s in rows:
            assert type(lo)==type(hi)==int and lo==end<hi
            end=hi
            a,pa=check_one(r,B,k,lo,hi)
            peak=max(peak,pa)
            if s is None:
                assert a==X-Y
            else:
                b,pb=check_one(s,B,k,lo,hi)
                peak=max(peak,pb)
                separate(a,b,Q(lo,10000))
        assert end>=30000
        print("B",B,"k",k,"intervals",len(rows),"peak <=",Q((10000*peak).__ceil__(),10000),flush=True)


if __name__=="__main__":
    assert 2*(2**22-2)**1000 > (2**22)**1000
    verify()
