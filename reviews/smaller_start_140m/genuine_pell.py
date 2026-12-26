"""Positive control: every genuine Pell point t=T_k-1 must survive the middle stage
and be reconstructed exactly (independent factorisation with sympy)."""
import os,sys; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..'))
from collections import Counter
from math import isqrt
from sympy import factorint
import middle_reconstruct as mid, quartic_squarefree as q
def sqf(n):
    k=2
    while k*k<=n:
        if n%(k*k)==0:return False
        k+=1
    return True
def pattern(t):
    S=[];F=[]
    for i in range(3):
        f=factorint(t+i) if t+i>1 else {}
        S.append(tuple(sorted(f)));F.append(1)
        for p,e in f.items():
            if e%2:F[-1]*=p
    return tuple(S),tuple(F)
c=Counter();bad=[]
DMAX=int(sys.argv[1]);TMAX=10**int(sys.argv[2])
for d in range(2,DMAX+1):
    if isqrt(d)**2==d or not sqf(d):continue
    T1,U1=q.fundamental(d)
    T,U=T1,U1;k=1
    while T<TMAX:
        t=T-1
        if t>0:
            S,F=pattern(t)
            r,y=mid.check(t,S,F,100000)
            c[r]+=1
            if r!="reconstructed_anchor":bad.append((d,k,t,r))
        T,U=T*T1+d*U*U1,T*U1+U*T1;k+=1
print(sorted(c.items()));print("bad",bad[:20])
