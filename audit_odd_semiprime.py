"""Recount independently using a least-factor table and direct exponent classes."""
from array import array
from bisect import bisect_right
from math import isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 100000000
# Odd integer 2i+1. A zero entry beyond index zero denotes a prime.
fac = array("H",[0])*((N+2)//2)
for i in range(3,isqrt(N+1)+1,2):
    if not fac[i//2]:
        start = i*i//2
        fac[start::i] = array("H",[i])*((len(fac)-start+i-1)//i)
primes = [p for p in range(3,N//3+1,2) if not fac[p//2]]
small = [p for p in primes if p <= 499]

def twos(n):
    k = 0
    while n%2 == 0:
        n //= 2
        k += 1
    return k

def order2(a,l):
    x = pow(a,(l-1)//2**twos(l-1),l)
    h = 0
    while x != 1:
        x = x*x%l
        h += 1
        assert h < 32
    return h

def valid(n,p,q,s):
    while n%2 == 0:
        n //= 2
    pool = set()
    while n>1:
        l = fac[n//2] or n
        if order2(p,l) == order2(q,l) == s+1:
            pool.add(l)
        n //= l
    return pool

def closure(A,b,L):
    seen = {b}
    todo = [b]
    while todo:
        t = todo.pop()
        for a in A:
            x = t*a%L
            if x not in seen:
                todo.append(x)
                seen.add(x)
    return seen

def check(p,q):
    sign = p%8 if p%8 == 1 else -1
    if p%8 not in (1,7) or twos(p-sign) != twos(q-1):
        return "early"
    k = p*q
    s = twos(k-sign)-twos(q-1)
    assert s > 0
    A,B = valid(k+1,p,q,s),valid(k-1,p,q,s)
    if not A or not B:
        return "pool"
    for l in small:
        if l in (p,q):
            continue
        residues = range(1,2*l,2)
        left = closure(A,2 if sign==1 else 1,l)
        right = closure(B,1 if sign==1 else 2,l)
        centers = {k*pow(p,j*2**s,l)%l for j in residues}
        for j in residues:
            m = k*pow(q,j*2**s,l)%l
            # Odd representative for division by two over the integers.
            m += l if m%2 == 0 else 0
            n = m+k*((m*m-1)//2)
            if n%l in centers and (1+k*((m+1)//2))%l in left and (1+k*((m-1)//2))%l in right:
                break
        else:
            return l
    raise AssertionError((p,q))

count = Counter()
pairs = 0
for i,a in enumerate(primes):
    if a*a>N:
        break
    end = bisect_right(primes,N//a)
    pairs += end-i-1
    for b in primes[i+1:end]:
        if a%8==1:
            count[check(b,a)] += 1
        if b%8==1:
            count[check(a,b)] += 1
print("Distinct products",pairs,"orientations",2*pairs)
print("Early exclusions",2*pairs-sum(count.values())+count["early"],"empty pool",count["pool"])
print("First local exclusion:",sorted((t,c) for t,c in count.items() if isinstance(t,int)))
