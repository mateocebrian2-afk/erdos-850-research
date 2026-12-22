#!/usr/bin/env python3
"""All solutions of #850 whose six numbers x+i, y+i are P-smooth (largest prime <= P).

A solution has rad(x+i)=rad(y+i), so all six numbers are P-smooth iff the
prime support of the six is in the primes <= P.  Consecutive smooth triples:
n(n+2)=(n+1)^2-1 = D*Y^2, D squarefree P-smooth, X=n+1 solves X^2-D*Y^2=1 with Y P-smooth.
Lehmer (1964): such X are X_k, k<=max(3,(P+1)//2), powers of the fundamental solution.
We also need n+1=X P-smooth.  Then pairs of triples with equal radicals per coordinate are solutions.
Usage: smooth_triples.py P
"""
import sys, itertools, math, time
P=int(sys.argv[1])
primes=[p for p in range(2,P+1) if all(p%q for q in range(2,int(p**.5)+1))]
K=max(3,(P+1)//2)
def smooth(n):
    for p in primes:
        while n%p==0: n//=p
    return n==1
def fund(D):
    a0=math.isqrt(D); assert a0*a0!=D
    m,d,a=0,1,a0; p0,p1=1,a0; q0,q1=0,1
    while p1*p1-D*q1*q1!=1:
        m=d*a-m; d=(D-m*m)//d; a=(a0+m)//d
        p0,p1=p1,a*p1+p0; q0,q1=q1,a*q1+q0
    return p1,q1
def rad(n):
    r=1
    for p in primes:
        if n%p==0: r*=p
    return r
triples=set(); t0=time.time(); nD=0
for r in range(1,len(primes)+1):
    for S in itertools.combinations(primes,r):
        D=math.prod(S)
        if D==1: continue
        nD+=1
        x1,y1=fund(D)
        x,y=x1,y1
        for k in range(1,K+1):
            if x>=3 and smooth(y) and smooth(x): triples.add(x-1)
            x,y=x*x1+D*y*y1, x*y1+y*x1
print(f"P={P} squarefree D tried={nD} K={K} smooth consecutive triples (n>=2)={len(triples)} time={time.time()-t0:.1f}s")
# add triples with n+1=2 (n=1: 1,2,3) handled separately; n>=1 requires X>=2
if P>=3: triples.add(1)
T=sorted(triples)
sig={}
sols=[]
for n in T:
    s=(rad(n),rad(n+1),rad(n+2))
    for m in sig.get(s,[]): sols.append((m,n))
    sig.setdefault(s,[]).append(n)
print("largest n:",T[-1],"count:",len(T))
print("solutions (x<y):",sols)
if len(sys.argv)>2: print(T)
