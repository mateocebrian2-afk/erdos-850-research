"""Necessary conditions on changes of exponent parity in Erdos #850."""
from math import gcd
from functools import lru_cache
from itertools import product

def signature(t):
    v = (t & -t).bit_length()-1
    return (v % 2,(t >> v) % 8)

def descriptor(c):
    return c%2,tuple(signature(c+h) for h in (-1,0,1))

types = sorted(set(map(descriptor,range(3,258))))

def flip(x):
    return (-1)**((x-1)//2 % 2)

def two(x):
    return (-1)**((x*x-1)//8 % 2)

@lru_cache(None)
def allowed(e,i):
    # For q odd dividing C+j the Legendre symbol (e_i/q) equals +1
    # whenever j differs from i. Multiply over the odd part of C+j.
    E = e >> (1-e%2)
    signs=set()
    for s in types:
        for j,(v,t) in enumerate(s[1]):
            if i==j:
                continue
            z = (two(t) if e%2==0 else 1)
            if E%4==3:
                z *= flip(t)
            if i>j:
                z *= flip(E)
            if (abs(j-i)==2) != bool(v):
                z *= two(E)
            if z!=1:
                break
        else:
            signs.add(s)
    return signs

def at_two(triple):
    S = set.intersection(*(allowed(e,i) for i,e in enumerate(triple)))
    want = tuple(signature(e) for e in triple)
    for parity,a in S:
        b=tuple((u^v,r*t%8) for (u,r),(v,t) in zip(a,want))
        if (parity,b) in S:
            return True
    return False

@lru_cache(None)
def factors(n):
    ps=[]
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            if n%p==0:
                return None
            if p>2: ps.append(p)
            if n==1: break
    return ps

@lru_cache(None)
def pair(a,b):
    if gcd(a,b)>2:
        return False
    return (all(pow(b,(p-1)//2,p)==1 for p in factors(a)) and
            all(pow(a,(p-1)//2,p)==1 for p in factors(b)))

def odd_test(t):
    for p in (3,5,7,11,13,17):
        chi = tuple(pow(x,(p-1)//2,p) for x in t)
        if sum(v!=1 for v in chi)<=1:
            continue
        if chi not in external[p]:
            return False
    return True

external={p:{tuple(pow((a+j)*(b+j),(p-1)//2,p) for j in (-1,0,1))
             for a,b in product(range(2,p-1),repeat=2)}
          for p in (3,5,7,11,13,17)}

def sieve(minimum, med, top):
    # Generate unordered endpoints a<c. Test both orientations below.
    L=max(2*med,2*top)
    v=[n for n in range(minimum,L+1) if factors(n) is not None]
    left=[]
    for a in v:
        for b in v:
            if a*b>max(med,top):
                break
            if a==b or gcd(a,b)!=1 or not pair(a,b):
                continue
            for c in v:
                if c<=a or c==b:
                    continue
                if gcd(b,c)!=1 or gcd(a,c)>2:
                    continue
                ds=sorted([a*b,b*c,a*c//gcd(a,c)**2])
                if ds[1]>med and ds[2]>top:
                    continue
                if pair(a,c) and pair(b,c):
                    for t in ((a,b,c),(c,b,a)):
                        if odd_test(t) and at_two(t):
                            left.append((ds,t))
    print("minimum",minimum,"median <=",med,"or maximum <=",top,"survivors",len(left))
    if left:
        raise ArithmeticError(sorted(left)[:5])

if __name__=="__main__":
    print("2-adic descriptors",len(types))
    sieve(1,18,61)
    sieve(2,61,1270)
