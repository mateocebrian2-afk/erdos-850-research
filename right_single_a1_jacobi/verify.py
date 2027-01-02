#!/usr/bin/env python3
"""Exact a=1, b>=3 Jacobi sieve over C<=10^9.
All prime candidates are enumerated by sieving two arithmetic progressions.
Any modular survivor is handled by the earlier exact integer LLL certificates.
"""
from math import isqrt
from collections import defaultdict
from pathlib import Path
import runpy

root=Path(__file__).resolve().parents[1]
mod=runpy.run_path(str(root/"right_single_external_five_variable"/"verify.py"),run_name="external_five_certificates")
check,small,bad=(mod[n] for n in ("check","small","bad"))
MAX=10**9
P_LIMIT=100000

def primes(N):
    a=bytearray(b"\x01")*(N+1)
    a[0:2]=b"\x00\x00"
    for p in range(2,isqrt(N)+1):
        if a[p]:
            a[p*p::p]=b"\x00"*((N-p*p)//p+1)
    return [p for p in range(2,N+1) if a[p]]

ps=primes(max(isqrt(MAX),P_LIMIT))

def factor(n):
    out=[]
    for p in ps:
        if p*p>n: break
        if n%p==0:
            e=0
            while n%p==0: n//=p; e+=1
            out.append((p,e))
    if n>1: out.append((n,1))
    return out

def order2(p):
    M=p-1
    for q,_ in factor(M):
        while M%q==0 and pow(2,M//q,p)==1:
            M//=q
    return M

def divisors(n):
    out=[1]
    for p,e in factor(n):
        old=out[:]
        for j in range(1,e+1):
            out.extend(x*p**j for x in old)
    return sorted(out)

def prime_progression(r):
    # C = 360 k + r, r=37 or253; both coprime to360.
    last=(MAX-r)//360
    a=bytearray(b"\x01")*(last+1)
    for p in ps:
        if p*p>MAX: break
        if 360%p==0: continue
        k=(-r*pow(360,-1,p))%p
        if k<=last and 360*k+r==p: k+=p
        if k<=last: a[k::p]=b"\x00"*((last-k)//p+1)
    for k in range(max(0,(10000-r)//360+1),last+1):
        if a[k]: yield 360*k+r

def char(a,C):
    x=pow(a%C,(C-1)//2,C)
    return 0 if x==0 else (1 if x==1 else -1)

def expected(p):
    return 1 if p%8 in (1,7) else -1

# Every p in this set divides 2^36-1 and therefore 2^v-1.
fixed=[5,7,13,19,37,73,109]
fixed_res={p:{a for a in range(1,p) if pow(a,(p-1)//2,p)==(1 if expected(p)==1 else p-1)} for p in fixed}
# C=1 mod4, so (C/p)=(p/C); pre-index more small primes by their exact order.
byord=defaultdict(list)
for p in ps:
    if p>P_LIMIT: break
    if p in (2,3): continue
    o=order2(p)
    if o%8!=0: byord[o].append(p)

def candidate_pool(C):
    q=order2(C)//4
    assert 4*q==order2(C) and q%2
    if q%4!=1 or q%9!=0:return None
    h=0;a=q
    while a%3==0: a//=3;h+=1
    if h%2:return None
    return q

def mod_sieve():
    counts=[0,0,0,0,0]
    survivors=[]
    for r in (37,253):
        for C in prime_progression(r):
            counts[0]+=1
            if any(C%p not in fixed_res[p] for p in fixed):continue
            counts[1]+=1
            q=candidate_pool(C)
            if q is None:continue
            counts[2]+=1
            ds=divisors(q)
            passed=True
            for n in ds:
                if n==1:continue
                x=pow(2,n,C)
                h=1;a=n
                while a%3==0:a//=3;h+=1
                if char(x-1,C)!=1 or char(x+1,C)!=(-1 if h%2 else 1):
                    passed=False; break
                if (x*x+1)%C and char(x*x+1,C)!=1:
                    passed=False; break
            if not passed:continue
            counts[3]+=1
            for d in ds:
                for scale in (1,2,4):
                    for p in byord.get(scale*d,()):
                        if p!=C and char(p,C)!=expected(p):
                            passed=False;break
                    if not passed:break
                if not passed:break
            if not passed:continue
            counts[4]+=1
            survivors.append(C)
    return counts,survivors

def exhaustive_for_C(C):
    # Extra-C bounds of PR 243, since log C<22 for C<=10^9.
    for B,S in [(2*10**33,10**110),(2*10**19,10**70),(8*10**18,10**69)]:
        assert check(B,S,C),(B,S,C)
    lim=10**69
    x=8
    rs=set()
    n=0
    while x<lim:
        y=3
        while x*y<lim:
            z=C*C
            while x*y*z<lim:
                r=x*y*z+1
                if r%5==2 and all(r==p or r%p for p in small) and all((2*r-1)%p for p in bad):
                    for k in (100,104,108):
                        if check(8*10**18,10**k,C,r):break
                    else: raise AssertionError(("missing lattice",C,r))
                    if r<1<<520:rs.add(r)
                    n+=1
                z*=C*C
            y*=9
        x*=4
    cap=1<<520
    pairs=0;hits=[]
    for c in range(1,520,2):
        x=3**c
        if x>=cap:break
        y=C;d=1
        while x*y<cap:
            pairs+=1
            z=x*y+1
            v=(z&-z).bit_length()-1
            if v>=4 and v%16==4 and (z>>v) in rs:
                hits.append((C,c,d,v,z>>v))
            y*=C*C;d+=2
    print("extra C",C,"lattices",n,"endpoint pairs",pairs,"hits",hits,flush=True)
    assert not hits

def main():
    counts,survivors=mod_sieve()
    print("exact prime range",MAX,"counts",counts,"survivors",survivors,flush=True)
    for C in survivors:exhaustive_for_C(C)
    print("All a=1,b>=3,C<=10^9 charts excluded.",flush=True)
if __name__=="__main__":main()
