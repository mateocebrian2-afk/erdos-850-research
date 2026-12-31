"""Exploratory rational anchor search. Scores are not proof certificates."""
import math
from math import gcd, log2
def v2(n):
    n=abs(n);return (n&-n).bit_length()-1 if n else 0
def nearest(t,b):
    if t<0:return -nearest(-t,b)
    return (2*t+b-1)//(2*b)
def gauss(root,M):
    a=(M,0);b=(root,1)
    def norm(a):return sum(x*x for x in a)
    while True:
        if norm(a)>norm(b):a,b=b,a
        k=nearest(sum(x*y for x,y in zip(a,b)),norm(a))
        if k==0:return a,b
        b=tuple(y-k*x for x,y in zip(a,b))
def root_mod(A,m,v):
    # odd derivative Hensel by exact bit lift
    x=1
    for k in range(1,v):
        if (pow(x,m,1<<(k+1))-A)%(1<<(k+1)): x+=1<<k
    assert (pow(x,m,1<<v)-A)%(1<<v)==0
    return x
for m in (5,7):
  for r in range(1,(m-1)//2+1):
    seen=set(); best=[]
    # leading asymptotic common-divisor savings from all favourable intervals
    # computed via digamma: for m=5, tau=3/5,4/5; for m=7, tau=4/7,5/7,6/7.
    import mpmath as mp
    saving=float(sum(-mp.digamma(j/m)-mp.euler for j in range((m+1)//2,m))/((m-1)//2*mp.log(2)))
    for sign in (-1,1):
      A0=sign*3**r
      V=768
      x=root_mod(A0,m,V)
      for v in range(2,V+1):
        a,b=gauss(x%(1<<v),1<<v)
        for i in range(-4,5):
          for j in range(-4,5):
            A=i*a[0]+j*b[0];B=i*a[1]+j*b[1]
            if not A or not B or not A&1 or not B&1: continue
            if B<0:A=-A;B=-B
            # Allow negative rational as complementary sign.
            if gcd(A,B)>1 or (A,B,A0) in seen:continue
            seen.add((A,B,A0))
            t=A**m-A0*B**m
            if not t:continue
            vv=v2(t)
            av,bv=A**m,A0*B**m
            # opposite real signs: Jacobi cancellation; same signs: triangle with square-root bound
            if av*bv<0: h=log2(abs(t))
            else:
                ha,hb=log2(abs(av)),log2(abs(bv))
                h=max(ha,hb)+2*log2(1+2**(-abs(ha-hb)/2))
            z=abs(t);vm=0
            while z%m==0: z//=m;vm+=1
            cost=(m/(m-1) if vm==0 else 1/(m-1) if vm==1 else 0)*log2(m)-saving
            score=(h+cost)/(2*vv) if vv else 1000
            if len(best)<3 or score<best[-1][0]:
                best=sorted(best+[(score,m,r,A,B,A0,vv, h,vm,cost)])[:3]
    print('target',1-(1+1/m)/(m+.5),best,flush=True)
