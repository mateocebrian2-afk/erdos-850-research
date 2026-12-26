"""Finite check for ENDPOINT_SUPPORT.md. Python 3 and python-flint 0.9.0."""
from collections import Counter
from functools import lru_cache
from math import isqrt, prod
import sys
from flint import fmpz_mat, arb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")
AUDIT = "--audit" in sys.argv
LIMIT = 100000
ctx.prec = 1200


def supports():
    # Keep only inclusion-maximal odd squarefree products up to LIMIT.
    factors = [[] for _ in range(LIMIT+1)]
    for p in range(2,LIMIT+1):
        if not factors[p]:
            for n in range(p,LIMIT+1,p):
                factors[n].append(p)
    valid = {n for n in range(1,LIMIT+1,2) if prod(factors[n])==n}
    maxima = valid.copy()
    for n in valid:
        for p in factors[n]:
            maxima.discard(n//p)
    if AUDIT:
        # Independent recursion. Every non-maximal product admits one more prime.
        primes = [n for n in range(3,LIMIT+1,2)
                  if all(n%j for j in range(3,isqrt(n)+1,2))]
        def extend(n,parts):
            maximal = True
            for p in primes:
                if n*p>LIMIT:
                    break
                if p not in parts:
                    maximal = False
                if not parts or p>parts[-1]:
                    yield from extend(n*p,parts+(p,))
            if maximal:
                yield n
        assert set(extend(1,()))==maxima
    for n in sorted(maxima):
        P = (2,*factors[n])
        assert len(P)<=6 and prod(P)==2*n
        yield P[::-1] if AUDIT else P


@lru_cache(None)
def log_bounds(u,v):
    # Return an interval for 2^800 log((v+u)/(v-u)) by positive series.
    assert 0<=3*u<=v
    scale = 1<<800
    # Lower and upper bounds on scale*(u/v)^(2j+1).
    lo,hi = scale*u//v, -(-scale*u//v)
    a = b = 0
    for j in range(270):
        a += 2*lo//(2*j+1)
        b += -(-2*hi//(2*j+1))
        lo = lo*u*u//(v*v)
        hi = -(-hi*u*u//(v*v))
    # Tail is at most 2*hi/(1-1/9).
    return a,b+3*hi


@lru_cache(None)
def rounded(p,r):
    # Nearest integer to 2^r log(p).
    if AUDIT:
        v = p.bit_length()-1
        a,b = log_bounds(1,3)
        c,d = log_bounds(p-2**v,p+2**v)
        def rnd(x):
            return (x+(1<<(799-r)))>>(800-r)
        assert rnd(a*v+c)==rnd(b*v+d)
        return rnd(a*v+c)
    y = (arb(p).log()*2**r + arb(1)/2).floor()
    z = y.unique_fmpz()
    assert z is not None
    return int(z)


def reduce_basis(P,r):
    n = len(P)
    rows = [[(p.bit_length()-1)*int(i==j) for j in range(n)]
            + [rounded(p,r)] for i,p in enumerate(P)]
    B = fmpz_mat(rows)
    R,T = B.lll(transform=True)
    assert abs(T.det())==1 and T*B==R
    return T,R*R.transpose()


def upper_bits(P):
    b = 2**100
    scales = ([660,110,72,58,51,46,42,38,34,30] if AUDIT else
              [640,102,70,56,49,44,40,36,32,28])
    for r in scales:
        _,G = reduce_basis(P,r)
        Z = G.tolist()
        prev = 1
        lower = []
        for i in range(1,len(P)+1):
            det = int(fmpz_mat([row[:i] for row in Z[:i]]).det())
            assert det>0
            lower.append(det//prev)
            prev = det
        C = min(lower)
        if C>75*b*b:
            u = isqrt(C-50*b*b)-5*b
            if u>0:
                b = min(b,r+3-u.bit_length())
                if b<=27:
                    return 0
    return b


def vectors(G,radius2):
    # Fraction-free symmetric elimination, then enumerate the entire ellipsoid.
    Z = [[int(x) for x in row] for row in G.tolist()]
    n = len(Z)
    old = 1
    for i in range(n):
        diag = Z[i][i]
        assert diag>0
        for j in range(i+1,n):
            for k in range(i+1,n):
                num = Z[j][k]*diag-Z[j][i]*Z[i][k]
                Z[j][k],rem = divmod(num,old)
                assert rem==0
        old = diag
    z = [0]*n
    def visit(i,left):
        if i<0:
            yield z
            return
        den = Z[i][i]
        prev = Z[i-1][i-1] if i else 1
        offset = sum(Z[i][j]*z[j] for j in range(i+1,n))
        width = isqrt(left*prev)
        for t in range(-((width+offset)//den),(width-offset)//den+1):
            z[i] = t
            x = den*t+offset
            nxt,rem = divmod(left*prev-x*x,den)
            assert rem==0 and nxt>=0
            yield from visit(i-1,nxt)
    yield from visit(n-1,radius2*Z[-1][-1])


def check_block(P,low,b,stats):
    r = low + (2*b).bit_length()-1
    T,G = reduce_basis(P,r)
    columns = list(zip(*[[int(x) for x in row] for row in T.tolist()]))
    radius2 = 50*b*b+(5*b+3*(1<<(r-low)))**2
    for z in vectors(G,radius2):
        stats["vectors"] += 1
        # Both signs give the same ordered pair after sorting.
        if next((x for x in z if x),0)<=0:
            continue
        ex = [sum(x*y for x,y in zip(z,col)) for col in columns]
        if any(sum(max(0,s*x)*(p.bit_length()-1) for p,x in zip(P,ex))>=5*b
               for s in (1,-1)):
            continue
        u = prod(p**x for p,x in zip(P,ex) if x>0)
        v = prod(p**-x for p,x in zip(P,ex) if x<0)
        u,v = max(u,v),min(u,v)
        assert u>v
        if u.bit_length()>5*b or (u-v)*(2**low-1)>=2*v:
            continue
        stats["near ratios"] += 1
        for g in (1,2,4):
            if g*v<2**(low*2):
                continue
            def cubic(t):
                return u*(t+1)**3-v*(t-1)**3-2*g*u*v
            left,right = 2**low,1<<(2*b)
            if cubic(left)>0 or cubic(right)<0:
                continue
            stats["cubic searches"] += 1
            while right-left>1:
                mid = (left+right)//2
                if cubic(mid)>0:
                    right = mid
                else:
                    left = mid
            assert cubic(left)<0<cubic(right),(P,ex,g,left,right)


def main():
    # At X=2^100, log(N/3)>X/2 and 1+log(10X)<80.
    assert 2*30**9*6**5*12**6*80<2**99
    assert 3*5*7*11*13*17>LIMIT
    stats = Counter()
    for P in supports():
        stats["maximal supports"] += 1
        b = upper_bits(P)
        if not b:
            continue
        stats["supports needing enumeration"] += 1
        step = 3 if AUDIT else 4
        for low in range(27,b,step):
            check_block(P,low,min(b,low+step),stats)
    print("audit" if AUDIT else "primary", "odd radical limit",LIMIT)
    for name in ("maximal supports","supports needing enumeration","vectors",
                 "near ratios","cubic searches"):
        print(name,stats[name])
    print("No integral root remains.")


if __name__=="__main__":
    main()
