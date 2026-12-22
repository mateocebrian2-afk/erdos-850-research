"""Cross-check by recurrence and direct factor stripping, without rank pruning."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt, prod
import endpoint_pool as e


def direct_unit(d):
    # Test each convergent by its norm, independently of the production stop rule.
    a0 = isqrt(d)
    m,den,a = 0,1,a0
    h0,h1,k0,k1 = 0,1,1,0
    while True:
        h0,h1 = h1,a*h1+h0
        k0,k1 = k1,a*k1+k0
        if h1*h1-d*k1*k1==1:
            return h1,k1
        m = den*a-m
        den = (d-m*m)//den
        a = (a0+m)//den


def strip(n,P):
    rad = 1
    for p in P:
        if n%p==0:
            rad *= p
            while n%p==0:
                n //= p
    return rad if n==1 else None


def radical(n):
    r,p = 1,2
    while p*p<=n:
        if n%p==0:
            r *= p
            while n%p==0:
                n //= p
        p += 1
    return r*n


def check(P):
    seen = set()
    grouped = defaultdict(list)
    for mask in range(1,1<<len(P)):
        d = prod(p for j,p in enumerate(P) if mask>>j&1)
        T,U = direct_unit(d)
        if strip(U,P) is None:
            continue
        a,b = 1,T
        for k in range(1,max(2,(max(P)+1)//2)+1):
            if strip(b-1,P) and strip(b+1,P):
                seen.add((b,d,k))
                for gap in (1,2):
                    if gap==1 and b%2==0:
                        continue
                    x = (b-1)//2 if gap==1 else b-1
                    grouped[gap,strip(x,P),strip(x+gap,P)].append(x)
            a,b = b,2*T*b-a
    generated = list(e.enumerate_centers(P,Counter()))
    assert len(generated)==len(seen) and set(generated)==seen
    tests = 0
    for (gap,_,_),values in grouped.items():
        for x,y in combinations(values,2):
            for off in ((1,) if gap==2 else (-1,2)):
                if min(x,y)+off>0:
                    assert radical(x+off)!=radical(y+off)
                    tests += 1
    print(P,len(seen),'centers',tests,'failed extensions')
    return len(seen),tests


if __name__=='__main__':
    assert check(e.P)==(591,29)
    for pool in [(2,), (3,5,7), (2,5,13,17), (2,3,7,31)]:
        check(pool)
