#!/usr/bin/env python3
"""Exhaust all remaining order-nine k=l=1 charts with min(s,t)<=20,000.
SymPy proposes factorisations; all accepted factors have recursive exact
Lucas primality witnesses. No probable-prime decision is trusted.
"""
from functools import lru_cache
from math import gcd,isqrt,prod
from sympy import factorint
import hashlib

witnesses={}
@lru_cache(maxsize=None)
def factors(n):
    f=tuple(sorted((int(p),int(e)) for p,e in factorint(n).items()))
    assert prod(p**e for p,e in f)==n and all(e>0 for p,e in f)
    for p,_ in f: certify(p)
    return f

@lru_cache(maxsize=None)
def certify(p):
    assert p>=2
    if p==2: return
    assert p%2==1
    f=factors(p-1)
    ws=[]
    for q,_ in f:
        for a in range(2,min(p,10000)):
            if pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1:
                ws.append((q,a))
                break
        else: raise AssertionError(("missing Lucas witness",p,q))
    witnesses[p]=tuple(ws)

def prime_small(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def main():
    stats={k:0 for k in ("s","forms","distinct_factors","large_r","divisible","center_residue","r_residue","left_square")}
    hits=[]
    for s in range(7,20001,24):
        if not prime_small(s): continue
        stats["s"]+=1
        for eta in (-1,1):
            n=s**6+eta*s**3+1
            stats["forms"]+=1
            for r,_ in factors(n):
                stats["distinct_factors"]+=1
                if 2*r<=s*s+1: continue
                stats["large_r"]+=1
                Q=2*r-1
                if Q%s: continue
                stats["divisible"]+=1
                t=Q//s
                if t<=s or t%24!=7: continue
                stats["center_residue"]+=1
                if r%27!=1 or r%5 not in (2,4): continue
                z=r-1
                u=e=0
                while z%2==0: z//=2; u+=1
                while z%3==0: z//=3; e+=1
                if e<3 or e%2!=1 or u<2: continue
                print("order-nine residue survivor",s,t,r,eta,u,e,flush=True)
                stats["r_residue"]+=1
                # f even implies r-1 over its exact 2- and 3-parts is a square
                a=isqrt(z)
                if a*a!=z or a<=10000: continue
                stats["left_square"]+=1
                # t and sqrt(left odd part) may still be composite; never reject
                # a possible case on a probable-prime test.
                hits.append((s,t,r,eta,a))
        if stats["s"]%25==0: print(stats,flush=True)
    dig=hashlib.sha256()
    for p,ws in sorted(witnesses.items()):
        dig.update(f"{p}:{ws}\n".encode())
    print("counts",stats,"prime certificates",len(witnesses),"digest",dig.hexdigest(),"hits",hits,flush=True)
    # Any hit would require further analysis; reported as a hard failure.
    assert not hits

if __name__=="__main__": main()
