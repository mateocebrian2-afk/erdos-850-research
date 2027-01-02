#!/usr/bin/env python3
"""Exhaust the remaining external-five pattern for prime C <= 10000.
All lattice acceptance tests use exact integers, importing the PR 242
log-interval and determinant functions. fpylll only proposes bases.
"""
import sys
import hashlib
from pathlib import Path
from functools import lru_cache
from math import isqrt, gcd
from fpylll import IntegerMatrix, LLL
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"right_single_both_left_matveev"))
from verify import logint, det

@lru_cache(maxsize=2048)
def fixed_logs(C,scale):
    return [logint(n,scale) for n in (2,3,C)]

def check(B,scale,C,r=None):
    logs = fixed_logs(C,scale)+([] if r is None else [logint(r,scale)])
    n = len(logs)
    orig = [[int(i==j) for j in range(n-1)]+[l] for i,l in enumerate(logs)]
    A = IntegerMatrix.from_matrix(orig)
    LLL.reduction(A,delta=0.75)
    R = [[int(A[i,j]) for j in range(n)] for i in range(n)]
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

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

Cs=[p for p in range(7,10001) if p%8 in (5,7) and prime(p)]
small=[p for p in range(7,501) if prime(p)]
bad=[p for p in small if p%3!=1 or p%8 not in (1,7)]

def candidates(C):
    lim=10**67
    qr=C%5 in (1,4)
    r5=(4 if qr else 2) if C%8==5 else (2 if qr else 4)
    u=3 if r5==2 else 2
    x=2**u
    raw, ps, rows=0,0,[]
    while x<lim:
        y,e=3,1
        while x*y<lim:
            z,f=C*C,2
            while x*y*z<lim:
                r=x*y*z+1
                if r%5==r5:
                    raw+=1
                    if all(r==p or r%p for p in small):
                        ps+=1
                        if all((2*r-1)%p for p in bad):
                            rows.append((r,u,e,f))
                z*=C*C; f+=2
            y*=9; e+=2
        x*=4; u+=2
    return raw,ps,rows

def main():
    assert len(Cs)==621
    total=ps_total=kept=power_total=pair_total=0
    digest=hashlib.sha256()
    counts={}
    for i,C in enumerate(Cs):
        for B,scale in [(2*10**33,10**110),(2*10**19,10**70),(4*10**18,10**67)]:
            assert check(B,scale,C), (C,B,scale)
        n,s,rows=candidates(C)
        total+=n; ps_total+=s; kept+=len(rows)
        powers=set()
        cap=1<<520
        for r,u,e,f in rows:
            for k in (100,104,108):
                if check(4*10**18,10**k,C,r): break
            else:
                raise AssertionError(f"unverified lattice: C={C} r={r}")
            counts[k]=counts.get(k,0)+1
            digest.update(f"{C}:{r}:{k}\n".encode())
            p=r
            while p<cap:
                powers.add(p)
                p*=r*r
        power_total+=len(powers)
        c0=1 if C%8==5 else 2
        hits=[]
        for c in range(c0,520,2):
            x=3**c
            if x>=cap: break
            y,d=C,1
            while x*y<cap:
                pair_total+=1
                z=x*y+1
                v=(z&-z).bit_length()-1
                if v>=4 and v%2==0 and (z>>v) in powers:
                    hits.append((C,c,d,v,z>>v))
                d+=2; y*=C*C
        assert not hits,hits
        if (i+1)%25==0: print(f"C pools {i+1}/{len(Cs)}; certs {kept}; digest {digest.hexdigest()}",flush=True)
    print("C pools",len(Cs),"raw",total,"prime sieve",ps_total,"center sieve",kept,
          "odd prime-power superset",power_total,"pairs",pair_total,"hits 0",flush=True)
    print("4-log scales",counts,"digest",digest.hexdigest(),flush=True)
    assert (total,ps_total,kept,power_total,pair_total)==(3339315,926417,498815,784546,1172697)

if __name__=="__main__": main()
