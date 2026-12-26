"""Cross-check the shifts, size bounds and resultants by different computations."""
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
from flint import fmpz_mpoly_ctx, fmpz_poly
from check_two_sided import CASES

if not __debug__:
    raise RuntimeError("Enable assertions")

R = fmpz_mpoly_ctx.get(('x','y'))
x,y = R.gens()


def shifted(order,p,c):
    K,L,n,m = order
    bad = {}
    for i,j,z in p:
        for u in range(min(i+1, int(max(n/K,m))+1)):
            for v in range(j+1):
                if K*u+v>=n and u+L*v>=m:
                    break
                key = u,v
                bad[key] = bad.get(key,0) + z*comb(i,u)*comb(j,v)*c**(i+j-u-v)
    assert not any(bad.values())


def dyadic(e):
    # Upper approximation of 2^e with 8 fractional bits in the exponent.
    from math import isqrt
    scale = 1<<8
    n = -((-scale*e)//1)
    whole,r = divmod(n,scale)
    z = 1 << (r+32*scale)
    for _ in range(8):
        z = isqrt(z)
    return Q(z+1,1<<32)*Q(2)**whole


def polynomial(f,case,lo,hi):
    K,L,B,d = case
    n,m,p = f
    a = (n*L-m)/(K*L-1)
    b = (m*K-n)/(K*L-1)
    for c in (-1,0,1):
        shifted((K,L,n,m),p,c)
    for t in (lo,hi):
        loss = min(n,m)+(a+b)/1000
        W = 3*(a+b*t)-max(a,b)*d
        assert all(i+j*t<W for i,j,z in p)
        # The chord on each unit interval bounds the convex exponential from above.
        total = Q()
        for i,j,z in p:
            ex = B*(i+j*t-W)+loss
            whole = ex//1
            total += abs(z)*Q(2)**whole*(1+ex-whole)
        if total>=1:
            total = sum(abs(z)*dyadic(B*(i+j*t-W)+loss) for i,j,z in p)
        assert total<1
    return R.from_dict({(i,j):z for i,j,z in p})


def exclude(f,g):
    r = f.resultant(g,1)
    assert r and r.degrees()[1]==0
    z = fmpz_poly([int(r[(i,0)]) for i in range(r.degrees()[0]+1)])
    for a in (0,-1,1):
        while z(a)==0:
            z = z//fmpz_poly([-a,1])
    assert not any(i>=2 for i,e in z.roots())


def audit(group):
    case = tuple(map(Q,group['parameters']))
    K,L,B,d = case
    end = Q(1)
    for left,right,p,q in group['rows']:
        lo,hi = Q(left,10000),Q(right,10000)
        assert end==lo<hi
        end = hi
        f = polynomial(p,case,lo,hi)
        if q is None:
            assert f in ((x-y)**3,(x-y)**5*y*(y-1)*(y+1))
        else:
            exclude(f,polynomial(q,case,lo,hi))
    assert end>=L+d
    return ' '.join(map(str,case))+' OK'


if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    groups = json.loads(Path(__file__).with_name('two_sided.json').read_text())
    assert [tuple(group['parameters']) for group in groups]==CASES
    with ProcessPoolExecutor(max_workers=3) as pool:
        for line in pool.map(audit,groups):
            print(line,flush=True)
