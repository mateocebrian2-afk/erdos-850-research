"""Audit the boundary for D>16384, using only Python integers."""
from functools import lru_cache
from math import gcd


def value(D, h, c, n, delta):
    # Evaluate the unexpanded difference after multiplying by n^8.
    A = D*n*n + 2*h**4
    W = h**15*D - delta
    return (D**3*W + h*c*n**7)*n**4*A*A - h*(h**7*D**3*n**4+W)**2


@lru_cache(None)
def residues(h,c,n,p):
    return {d for d in range(p)
            if any(value(x,h,c,n,d)%p==0 for x in range(p))}


def coefficients(f):
    # Newton forward interpolation, using samples only.
    row = [f(i) for i in range(6)]
    out = [0]*6
    factor = [1]
    fac = 1
    for j in range(6):
        assert row[0] % fac == 0
        for i,k in enumerate(factor):
            out[i] += k*(row[0]//fac)
        row = [b-a for a,b in zip(row,row[1:])]
        factor = [x-j*y for x,y in zip([0]+factor, factor+[0])]
        fac *= j+1
    assert sum(a*7**i for i,a in enumerate(out))==f(7)
    return out


def evaluate(a,x):
    val=0
    for v in reversed(a):
        val=val*x+v
    return val


def roots(a,L,H):
    if H<L:
        return
    if H-L<8:
        for i in range(L,H+1):
            if evaluate(a,i)==0:
                yield i
        return
    # Interval Horner enclosure for nonnegative arguments.
    lo=hi=0
    for coeff in reversed(a):
        lo=lo*(L if lo>=0 else H)+coeff
        hi=hi*(H if hi>=0 else L)+coeff
    if lo>0 or hi<0:
        return
    mid=(L+H)//2
    yield from roots(a,L,mid)
    yield from roots(a,mid+1,H)


def check():
    count=left=hits=0
    for h in (1,2):
        for c in (1,-1):
            for n in range(1,2048):
                B=max(16385,(n**4+65535)//65536)
                # Round the absolute error up using one common denominator.
                den=B**3*n**8
                err=20*h**23*B*B*n**4+3*n**15+2**33
                center=4*h**19*(den//(n*n))
                possible=set(range((center-err)//den,(center+err)//den+2))
                possible.discard(0)
                count+=len(possible)
                for p in (13,17,19,23,29,31,37,41,43,47,53):
                    allowed=residues(h,c,n%p,p)
                    possible={d for d in possible if d%p in allowed}
                    if not possible:
                        break
                for d in possible:
                    left+=1
                    a=coefficients(lambda x:value(x,h,c,n,d))
                    # Any nonzero integer root divides the lowest nonzero coefficient.
                    top=abs(next(x for x in a if x))
                    for root in roots(a,B,top):
                        if gcd(root,n)==1:
                            hits+=1
                            print("candidate",root,h,c,n,d)
    print("audit delta tests, after sieve, large candidate roots:",count,left,hits)
    assert hits==0


if __name__=="__main__":
    check()
