#!/usr/bin/env python3
"""Exact finite checks for the proof, and a separate illustrative finite search."""
from math import isqrt

def P(k,c,e):
    z=(1<<c)*k
    return (z+e)*(z+2*e)//2 + (1<<(c-1))

def power_of(n,p):
    while n%p==0:
        n//=p
    return n==1

def prime_powers(limit):
    sieve=bytearray(b'\x01')*(limit+1)
    sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p]=b'\x00'*(((limit-p*p)//p)+1)
    for p in range(3,limit+1,2):
        if sieve[p]:
            k=p
            while k<=limit:
                yield p,k
                k*=p

def small_cases():
    candidates=[]
    for p,a,tmin,tmax in [(3,1,4,8),(5,1,6,6),(3,2,10,10)]:
        k=p**a
        for t in range(tmin,tmax+1,2):
            c=2
            while (1<<c)<=(p+1)*t:
                if p**(t//2-a)<(1<<c) and ((1<<(c-1))+1)%k==0:
                    for e in (-1,1):
                        val=P(k,c,e)
                        candidates.append((k,t,c,e,val,p**t))
                        assert val!=p**t
                c+=1
    print('Exact final candidate rows (k,t,c,sign,P,required):')
    for row in candidates:
        print(*row)
    assert len(candidates)==6

def experiment(limit=100000,max_c=60):
    # Necessary equations after the analytical reduction only.
    ks=pairs=tests=hits=0
    for p,k in prime_powers(limit):
        ks+=1
        for c in range(2,max_c+1):
            if ((1<<(c-1))+1)%k:
                continue
            pairs+=1
            for e in (-1,1):
                tests+=1
                hits+=power_of(P(k,c,e),p)
    print(f'Illustrative search: k<= {limit}, 2<=c<= {max_c}')
    print(f'Odd prime-power k values: {ks}; (k,c) passing condition (2): {pairs}; signed tests: {tests}; hits: {hits}')
    assert hits==0

if __name__=='__main__':
    small_cases()
    experiment()
