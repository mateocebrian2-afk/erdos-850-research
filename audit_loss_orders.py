"""Alternative enumeration for LOSS_ORDERS.md. Uses SymPy for factorization."""
import sys
from itertools import product
from functools import lru_cache
from collections import Counter
from math import isqrt, lcm, prod, gcd
from sympy import primerange, factorint, divisors, isprime

if not __debug__:
    raise RuntimeError("Enable assertions")

def v(n):
    assert n>0
    return (n & -n).bit_length()-1

@lru_cache(maxsize=250000)
def order(x,l):
    k = l-1
    for p in factorint(l-1):
        while k%p==0 and pow(x,k//p,l)==1:
            k //= p
    return k

def assignments(pool,base,h):
    # Choose odd exponents, then distribute even exponents or leave primes unused.
    for pattern in product(range(3),repeat=len(pool)):
        g,y,spare = [tuple(l for l,i in zip(pool,pattern) if i==s) for s in (1,2,0)]
        if not g:
            continue
        x0,y0 = prod(g),2*prod(y)
        if pow(x0,(base-1)//2,base)!=1 or pow(y0,(base-1)//2,base)!=1:
            continue
        if x0%8!=1 or y0%8!=2:
            continue
        eligible = lambda l,t: pow(t,(l-1)//2,l)==1
        if any(not eligible(l,y0) for l in g) or any(not eligible(l,x0) for l in y):
            continue
        for places in product(range(3),repeat=len(spare)):
            G = g+tuple(l for l,i in zip(spare,places) if i==1)
            H = y+tuple(l for l,i in zip(spare,places) if i==2)
            if not H:
                continue
            if any(not eligible(l,y0) for l in G) or any(not eligible(l,x0) for l in H):
                continue
            yield G,H,x0,y0

@lru_cache(maxsize=300000)
def residues(l,z):
    return {pow(z,2*i+1,l):i for i in range(order(z*z%l,l))}

@lru_cache(maxsize=600000)
def compatible(l,z,side,x,y):
    # Recover the centers up to a common sign using the two equations.
    k = (y-x)%l
    if not k:
        root = pow(2,-1,l) if side else -pow(2,-1,l)
        if x!=1 or l%8 not in ((1,7) if side else (1,3)):
            return -1
        return residues(l,z).get(root%l,-1)
    m = (x+y-2)*pow(k,-1,l)%l
    n = (x*(m+1)-1)%l
    a,b = (m,n) if side else (n,m)
    if pow(b*k,(l-1)//2,l)!=1:
        return -1
    return residues(l,z).get(a*pow(k,-1,l)%l,-1)

def advance(G,H,base,z,side,h,states,old,M):
    aux = [d+1 for d in divisors(M) if (old%d or (old==2 and d==2)) and isprime(d+1)
           and d+1 not in G+H and d+1!=base]
    def side_lifts(g,other,even):
        multiples = [prod(p**k for p,k in zip(g,E))
                     for E in product(range(0,M,old),repeat=len(g))]
        checks = [(l,lcm(*(order(pow(p,M,l),l) for p in g))) for l in other+(base,)]
        mask = 1<<min(h,v(M)+2)
        @lru_cache(maxsize=2048)
        def lift(x):
            return [x*y for y in multiples if x*y%mask==(2 if even else 1)
                    and all(pow(x*y,n,l)==1 for l,n in checks)]
        return lift
    gx,gy = side_lifts(G,H,False),side_lifts(H,G,True)
    check_sum = v(M)+2>h
    checks = [(l,order(z*z%l,l)) for l in aux]
    for a,b,prior,hit in states:
        for x in gx(a):
            for y in gy(b):
                if check_sum and (x+y-3)%(2<<h)!=1<<h:
                    continue
                seen = hit
                log = list(prior)
                for l,period in checks:
                    i = compatible(l,z%l,side,x%l,y%l)
                    if i<0:
                        break
                    if (x-y)%l==0:
                        if seen:
                            break
                        seen=True
                    if any((i-j)%gcd(period,n) for j,n in log):
                        break
                    if period>1:
                        log.append((i,period))
                else:
                    yield x,y,log,seen

def search(G,H,x,y,base,z,side,h,stats):
    M=2
    curr=[(x,y,[],False)]
    for new in (4,12,36,72,360,720,1440,4320):
        stats[new]+=len(curr)
        curr=list(advance(G,H,base,z,side,h,curr,M,new))
        if not curr:
            return
        M=new
    raise AssertionError((base,z,side,G,H,x,y,curr[:1]))

if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 10**12
    print("bound",N,flush=True)
    stats=[Counter(),Counter()]
    lo,hi = map(int,sys.argv[2:4]) if len(sys.argv)>3 else (3,isqrt(N)+1)
    for base in primerange(max(3,lo),min(hi,isqrt(N)+1)):
        if base%8==5:
            continue
        z=base**2
        while z<=N:
            pool=tuple(sorted(map(int,factorint((z+1)//2))))
            h=v(z-1)
            for side in (0,1):
                if base%8==(7 if side else 3):
                    continue
                cnt=stats[side]
                cnt["bases"]+=1
                if h<4 or len(pool)<2:
                    continue
                cnt["pools"]+=1
                for G,H,x,y in assignments(pool,base,h):
                    search(G,H,x,y,base,z,side,h,cnt)
            z*=base**2
    for k,c in zip("pq",stats):
        print(k,dict(c))
