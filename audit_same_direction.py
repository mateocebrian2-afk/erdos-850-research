"""Cross-check the shifts, size bounds and resultants by different computations."""
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
from flint import fmpz_mpoly_ctx, fmpz_poly
from check_same_direction import CASES

if not __debug__:
    raise RuntimeError("Enable assertions")

R = fmpz_mpoly_ctx.get(('x','y'))
x,y = R.gens()


def shifted(order,p,c):
    K,L,n,m = order
    bad = {}
    for i,j,z in p:
        for u in range(i+1):
            for v in range(j+1):
                if (not K or K*u+v>=n) and (not L or u+L*v>=m):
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
    word,K,L,start,stop = case
    n,m,p = f
    aa,bb = [],[]
    for tag,c in zip(word,(1,0,-1)):
        k,l = K,L
        if tag=='B' and 'H' in word:
            k,l = Q(3),Q(3)
        if tag in 'FX':
            k = 0
        if tag in 'RX':
            l = 0
        shifted((k,l,n,m),p,c)
        if k and l:
            a = (Q(n)-Q(m)/l)/(k-1/l)
            b = (Q(m)-a)/l
        else:
            a = Q(n)/k if k else Q()
            b = Q(m)/l if l else Q()
        assert a>=0 and b>=0
        assert (k*a+b if k else b)<=n and (a+l*b if l else a)<=m
        assert (not k or k*a+b==n) and (not l or a+l*b==m)
        aa.append(a)
        bb.append(b)
    for t in (lo,hi):
        # For rise-only constraints the endpoint with s=1 costs just b.
        overlap = min(n,m)
        if not any(aa):
            overlap = min(bb[0],bb[-1]) if bb[0]==bb[-1] else 0
            assert bb[0]==bb[-1] or bb[0]*bb[-1]==0
        loss = overlap+(sum(aa)+sum(bb))/1000
        W = sum(aa)+t*sum(bb)
        assert all(i+j*t<W for i,j,z in p)
        # The chord on each unit interval bounds the convex exponential from above.
        total = Q()
        for i,j,z in p:
            ex = 27*(i+j*t-W)+loss
            whole = ex//1
            total += abs(z)*Q(2)**whole*(1+ex-whole)
        if total>=1:
            total = sum(abs(z)*dyadic(27*(i+j*t-W)+loss) for i,j,z in p)
        assert total<1
    return R.from_dict({(i,j):z for i,j,z in p})


def exclude(f,g):
    r = f.resultant(g,1)
    assert r and r.degrees()[1]==0
    z = fmpz_poly([int(r[(i,0)]) for i in range(r.degrees()[0]+1)])
    for a in (0,-1,1):
        while z(a)==0:
            z = z//fmpz_poly([-a,1])
    assert not any(abs(i)>=2 for i,e in z.roots())


def audit(group):
    case = (group['parameters'][0],*map(Q,group['parameters'][1:]))
    word,K,L,start,stop = case
    end = start/10000
    for left,right,p,q in group['rows']:
        lo,hi = Q(left,10000),Q(right,10000)
        assert end==lo<hi
        end = hi
        f = polynomial(p,case,lo,hi)
        if q is None:
            assert f==x-y
        else:
            exclude(f,polynomial(q,case,lo,hi))
    assert end==stop/10000
    return ' '.join(map(str,case))+' OK'


if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    groups = json.loads(Path(__file__).with_name('same_direction.json').read_text())
    assert [tuple(group['parameters']) for group in groups]==CASES
    with ProcessPoolExecutor(max_workers=3) as pool:
        for line in pool.map(audit,groups):
            print(line,flush=True)
