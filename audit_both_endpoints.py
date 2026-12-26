"""Alternative expansion and resultant interpolation check for BOTH_ENDPOINTS.md.
Python 3, python-flint. Run with assertions enabled.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import json
import flint

if not __debug__:
    raise RuntimeError("Enable assertions")

ctx = flint.fmpz_mpoly_ctx.get(("z","w"))
Z, W = ctx.gens()


@lru_cache(None)
def dyadic(r):
    # Upper bound on 2^(r/2048) with 32 fractional bits.
    n = 1 << (r+32*2048)
    for _ in range(11):
        n = isqrt(n)
    assert (n+1)**2048 > 1 << (r+32*2048)
    return Q(n+1, 2**32)


def bound(x):
    k, r = divmod((2048*x).__ceil__(), 2048)
    return Q(2)**k * dyadic(r)



def record(row, B, k, left, right):
    n,m,d,terms = row
    if not k:
        d=Q(2*n,5)
    assert 0<2*d<=n<=Q(5,2)*d
    for z in (1,2):
        bad = defaultdict(int)
        for i,j,c in terms:
            for a in range(min(i, max((n-1)//5, Q(d,2).__ceil__()-1))+1):
                for b in range(min(j,max((n-1-5*a)//2,(d-2*a).__ceil__()-1))+1):
                    bad[a,b] += c*comb(i,a)*comb(j,b)*z**(i+j-a-b)
        assert not any(bad.values())
    assert min(5*i+2*j for i,j,c in terms) >= n
    assert min(i+3*j for i,j,c in terms) >= m
    v=Q(m-Q(n,5),3-Q(2,5))
    u=m-3*v
    assert 5*u+2*v == n and u+3*v == m and min(u,v) >= 0
    a = u+d-k*5*(Q(d,2)-Q(n,5))
    loss = max(Q(d,2),u+v)
    sums=[]
    for t in (left,right):
        size = Q(0)
        for i,j,c in terms:
            gap = a+t*v-i-j*t
            assert gap > 0
            size += abs(c)*bound(loss+Q(d,1000)-B*gap)
        assert size < 1
        sums.append(size)
    f = sum(c*Z**i*W**j for i,j,c in terms)
    assert f and len(f.to_dict()) == len(terms)
    return f, max(sums)


def eliminate(a,b,points,t):
    """Interpolate the resultant at negative arguments, omitting known powers."""
    Poly = flint.fmpz_poly

    def get(f):
        return [(int(i),int(j),int(c)) for (i,j),c in f.to_dict().items()]

    f, g = get(a), get(b)
    m, n = [max(j for i,j,c in entries) for entries in (f,g)]
    assert m*n>0

    def highest(entries):
        return max(i+t*j for i,j,c in entries)

    def lowest(entries, z):
        expansion = defaultdict(int)
        for i,j,c in entries:
            for h in range(i+1):
                for k in range(j+1):
                    expansion[h,k] += c*comb(i,h)*comb(j,k)*z**(i+j-h-k)
        return min(5*h+2*k for (h,k),c in expansion.items() if c)

    limit = (n*highest(f)+m*highest(g)-t*m*n).__floor__()
    zeros = {}
    for z in (0,)+points:
        weight = n*lowest(f,z)+m*lowest(g,z)-2*m*n
        if z==0:
            # Dual bound from sorted marginal costs for both convex boundaries.
            # Use min of the two increments over the common baseline.
            inc=min(min(5*i+15*j for i,j,c in entries)-lowest(entries,0)
                    for entries in (f,g))
            r=min(m,n)
            weight += max(0,inc) + 2*sum(max(0,inc-13*j) for j in range(1,r))
            weight += (abs(m-n)+1)*max(0,inc-13*r)
        zeros[z] = max(0,(weight+4)//5)
    deg = limit-sum(zeros.values())
    assert deg>=0

    def at(entries,d,x):
        row = [0]*(d+1)
        for i,j,c in entries:
            row[j] += c*x**i
        return Poly(row)

    # Build the Newton interpolant incrementally at distinct negative points.
    r, basis = Poly([]), Poly([1])
    x = -2
    for _ in range(deg+1):
        p,q = at(f,m,x),at(g,n,x)
        while p.degree()!=m or q.degree()!=n:
            x -= 1
            p,q = at(f,m,x),at(g,n,x)
        value = p.resultant(q)
        for z,h in zeros.items():
            value, rem = divmod(value,(x-z)**h)
            assert not rem
        c, rem = divmod(value-r(x),basis(x))
        assert not rem
        r += c*basis
        basis *= Poly([-x,1])
        x -= 1
    return r


def check(data, B, k):
    points=(1,2)
    t, peak, pairs = Q(1), Q(), 0
    for low, high, first, second in data:
        end = Q(high,10000)
        assert Q(low,10000) == t < end
        a, s = record(first,B,k,t,end)
        peak = max(peak,s)
        if second is None:
            assert a==Z-W
        else:
            b, s = record(second,B,k,t,end)
            peak = max(peak,s)
            common = a.gcd(b)
            if not common.is_constant():
                a,b = a//common,b//common
                for factor in (Z,Z-1,Z-2,W,W-1,W-2,Z-W,Z**3-W):
                    while not common % factor:
                        common = common//factor
                assert common.is_constant()
            assert a and b
            reduced = eliminate(a,b,points,(t+end)/2)
            assert reduced
            assert all(abs(z)<=2 for z,m in reduced.roots())
            pairs += 1
        t = end
    assert t == 3
    print(B,k, "intervals",len(data),"pairs",pairs,
          "peak below",Q(int(peak*1000000)+1,1000000),flush=True)



if __name__ == "__main__":
    assert ((Q(2**22-2,2**22))**1000)*2 > 1
    data=json.loads(Path(__file__).with_name("both_endpoints.json").read_text())
    assert len(data)==4
    for rows,B,k in zip(data,(22,26,34,56),(Q(1,12),Q(1,8),Q(1,6),Q())):
        check(rows,B,k)
