"""Illustrative exact count of excluded singleton endpoint support patterns.
Not a proof dependency; counts do not measure novelty relative to all prior tests.
"""
from itertools import combinations
from math import gcd,isqrt
from collections import Counter
import argparse

def sieve(n):
    s=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if s[p]==p:
            for j in range(p*p,n+1,p):
                if s[j]==j:s[j]=p
    return s

def factor(n,s):
    ans={}
    while n>1:
        p=s[n]
        ans[p]=ans.get(p,0)+1
        n//=p
    return ans

def even_order(p,M,fac,s):
    if gcd(p,M)!=1:return False
    phi=M
    for q in fac:phi=phi//q*(q-1)
    # The odd part of Euler's totient is a multiple of the order iff it is odd.
    while phi%2==0:phi//=2
    return pow(p,phi,M)!=1

def witnesses(M,g,s):
    D=M-g
    ans=[]
    for p,e in factor(D,s).items():
        if e%2 or (p==2 and g==2):continue
        if p==2:
            if (D//p**e)*pow(M,-1,8)%8==1:ans.append(p)
        elif pow((D//p**e)*pow(M,-1,p)%p,(p-1)//2,p)==1:
            ans.append(p)
    return ans

def run(lo,hi):
    s=sieve(2*hi+2); ct=Counter(); ex=[]
    for M in range(lo,hi+1):
        fac=factor(M,s)
        if len(fac)>2:continue
        for g in (1,2):
            E=g+2*M;f=factor(E,s)
            if len(f)!=3:continue
            w=witnesses(M,g,s)
            if not w:continue
            ps=[p for p in f if even_order(p,M,fac,s)]
            pairs=[(p,q) for p,q in combinations(ps,2) if any(r not in (p,q) for r in w)]
            if pairs:
                ct["parameter_pairs"]+=1
                ct["ordered_singleton_endpoint_pairs"]+=2*len(pairs)
                if len(ex)<10:ex.append((M,g,f,w,pairs))
    print("M range:",lo,hi)
    print(dict(ct))
    print("Examples (M,g, factorization E, eligible middle witnesses, unordered endpoint support pairs):",ex)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("--lo",type=int,default=1001)
    a.add_argument("--hi",type=int,default=100000)
    x=a.parse_args();assert x.lo>=3 and x.hi>=x.lo
    run(x.lo,x.hi)
