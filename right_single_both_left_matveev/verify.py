#!/usr/bin/env python3
"""Exact certificate of the finite both-left endpoint reduction.
Only the LLL basis search uses fpylll; every acceptance uses integers.
Requires fpylll and cysignals. No primality assumptions beyond a small-factor sieve.
"""
import hashlib
from functools import lru_cache
from math import isqrt
from fpylll import IntegerMatrix, LLL

N = 180
PAD = 10**9

def atanh_floor(p, q, S):
    # Lower approximation to S * log((q+p)/(q-p)). 0 <= p/q <= 1/3.
    assert 0 <= 3*p <= q and 3*S < 3**(2*N+1)
    t = S*p//q
    out = 0
    pp, qq = p*p, q*q
    for j in range(N):
        out += 2*t//(2*j+1)
        t = t*pp//qq
    return out # error < 5*N+1, see README

@lru_cache(maxsize=32)
def ln2_floor(C):
    return atanh_floor(1,3,C*PAD)

def logint(n,C):
    k = n.bit_length()-1
    m = 1 << k
    lo = k*ln2_floor(C)+atanh_floor(n-m,n+m,C*PAD)
    assert (k+1)*(5*N+1) < PAD
    return lo//PAD # 0 <= C ln(n)-result < 2

def det(M):
    M = [list(row) for row in M]
    n = len(M)
    z, sign = 1, 1
    for i in range(n-1):
        if M[i][i] == 0:
            j = next((j for j in range(i+1,n) if M[j][i]), None)
            if j is None: return 0
            M[i],M[j] = M[j],M[i]
            sign = -sign
        pivot = M[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                num = M[j][k]*pivot-M[j][i]*M[i][k]
                assert num%z == 0
                M[j][k] = num//z
            M[j][i] = 0
        z = pivot
    return sign*M[-1][-1]

@lru_cache(maxsize=32)
def fixed_logs(C):
    return [logint(n,C) for n in (2,3,5)]

def check(B,C,r=None):
    logs = fixed_logs(C) + ([] if r is None else [logint(r,C)])
    n = len(logs)
    orig = [[int(i==j) for j in range(n-1)]+[l] for i,l in enumerate(logs)]
    A = IntegerMatrix.from_matrix(orig)
    LLL.reduction(A,delta=0.75)
    R = [[int(A[i,j]) for j in range(n)] for i in range(n)]
    # Inclusion and equal determinant imply exactly the original lattice.
    assert all((row[-1]-sum(row[i]*logs[i] for i in range(n-1)))%logs[-1]==0 for row in R)
    assert abs(det(R)) == logs[-1]
    G = [[sum(x*y for x,y in zip(row,col)) for col in R] for row in R]
    T = (10*B)**2
    prev = 1
    for k in range(1,n+1):
        d = det([row[:k] for row in G[:k]])
        if d <= T*prev: return False
        prev = d
    return True

def candidates():
    lim = 10**58
    primes = [p for p in range(7,501) if all(p%d for d in range(2,isqrt(p)+1))]
    total, survived = 0, []
    x,u = 4,2
    while x<lim:
        y,e = 3,1
        while x*y<lim:
            z,f = 5,1
            while x*y*z<lim:
                total += 1
                r = x*y*z+1
                if all(r==p or r%p for p in primes):
                    survived.append((r,u,e,f))
                z*=5; f+=1
            y*=9; e+=2 # prior rank-six parity e odd; no restriction on f or u parity
        x*=2; u+=1
    return total,survived

def main():
    for B,C in [(2*10**33,10**107),(2*10**18,10**62),(6*10**17,10**60),(4*10**17,10**58)]:
        assert check(B,C)
        print(f"3-log integer lattice verified B={B} C={C}",flush=True)
    total, rows = candidates()
    assert total == 155325 and len(rows)==47841
    print(f"r candidates: {total}; small-prime sieve survivors: {len(rows)}",flush=True)
    B = 4*10**17
    counts, digest = {}, hashlib.sha256()
    for i,(r,u,e,f) in enumerate(rows):
        for k in (94,97,100):
            if check(B,10**k,r): break
        else:
            raise AssertionError(f"unverified lattice: {r} {u} {e} {f}")
        counts[k]=counts.get(k,0)+1
        digest.update(f"{r}:{k}\n".encode())
        if (i+1)%5000==0: print(f"4-log verified {i+1}/{len(rows)}",flush=True)
    print("4-log counts",counts,"digest",digest.hexdigest(),flush=True)
    cap = 1<<480
    powers = set()
    for r,_,_,_ in rows:
        p = r
        while p<cap:
            powers.add(p)
            p *= r*r
    assert len(powers)==85044
    hits=[]
    for c in range(1,480,2):
        for d in range(1,480,2):
            z = 3**c*5**d+1
            v = (z&-z).bit_length()-1
            if v>=4 and v%4==0 and (z>>v) in powers:
                hits.append((c,d,v,z>>v))
    print("odd exponent pairs",240**2,"prime-power superset",len(powers),"hits",hits,flush=True)
    assert not hits

if __name__=="__main__": main()
