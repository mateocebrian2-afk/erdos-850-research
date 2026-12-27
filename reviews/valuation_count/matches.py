"""All length-two matches with both members <= N, and the divisibilities (1), (3) and section 7 on them."""
import numpy as np, sys
from math import gcd
from collections import defaultdict
N=int(sys.argv[1]);M=N+2
spf=np.zeros(M+1,dtype=np.int64)
for p in range(2,int(M**0.5)+1):
    if spf[p]==0:
        blk=spf[p*p::p];blk[blk==0]=p
spf[spf==0]=np.arange(M+1)[spf==0]
def fac(n):
    f={}
    while n>1:
        p=int(spf[n]);f[p]=f.get(p,0)+1;n//=p
    return f
rad=np.ones(M+1,dtype=np.int64)
for p in np.nonzero(spf==np.arange(M+1))[0]:
    if p>=2:rad[p::p]*=p
key=defaultdict(list)
r=rad
for n in range(1,N+1):key[(int(r[n]),int(r[n+1]))].append(n)
pairs=[(a,b) for v in key.values() if len(v)>1 for i,a in enumerate(v) for b in v[i+1:]]
print("matches with n<m<=%d:"%N,sorted(pairs))
def v(p,n):
    e=0
    while n%p==0:n//=p;e+=1
    return e
c1=c3=c7=0;zero=[]
for n0,m0 in pairs:
    for n,m in ((n0,m0),(m0,n0)):          # both orders for (3) and (1)
        for q in fac(n):
            s=v(q,m);C=n//q;B=m//q**s;K=C**s+(-1)**s*B
            if K==0:zero.append((n,m,q))
            else: assert K%int(rad[n+1])==0;c3+=1
        for i in (0,1):
            x,y=n+i,m+i;e=1 if i==0 else -1
            for a in range(1,5):
                for b in range(1,5):
                    if gcd(a,b)!=1:continue
                    g=gcd(x**b,y**a);U,V=x**b//g,y**a//g
                    rhs=V*(-e)**b-U*(-e)**a
                    if U!=V: assert rhs!=0 and rhs%int(rad[x+e])==0;c1+=1
    n,m=n0,m0                                  # section 7 with n<m
    g0,g1=gcd(n,m),gcd(n+1,m+1);a,b=n//g0,(n+1)//g1;D=int(rad[a*b]) if a*b<=M else int(np.prod(list({**fac(a),**fac(b)}.keys()) or [1]))
    S=[]
    for i in (0,1):
        fx,fy=fac(n+i),fac(m+i);S.append(int(np.prod([p for p in fx if fx[p]!=2*fy.get(p,0)] or [1])))
    D=int(np.prod(list({**fac(a),**fac(b)}.keys()) or [1]))
    assert (n*(n+1))%(D*D*S[0]*S[1])==0;c7+=1
print("(3) checks",c3,"zero cases",zero,"; (1) checks",c1,"; section 7 checks",c7)
