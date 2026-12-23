import random
from math import isqrt
from itertools import combinations
def primes(n):
    s=[];p=2
    while p*p<=n:
        if n%p==0:
            s.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: s.append(n)
    return s
def leg(a,q): return 1 if pow(a%q,(q-1)//2,q)==1 else -1
def issq(a): return a>=0 and isqrt(a)**2==a
H={0:(-1,-2),1:(1,-1),2:(2,1)}
random.seed(1)
tested=0; bad=0; cases={1:0,2:0}; onesq=0
for trial in range(200000):
    n=random.randrange(3,10**9) if trial%2 else random.randrange(3,10**5)
    i=random.randrange(3)
    cols=primes(n)
    rows={h:[q for q in primes(abs(n-h)) if q>2] for h in H[i]}
    for k in range(1,len(cols)+1):
        for S in combinations(cols,k):
            d=1
            for p in S: d*=p
            if all(leg(d,q)==1 for h in H[i] for q in rows[h]):
                tested+=1
                e=n//d
                if d<=e: m,c=d,1
                else: m,c=e,2
                assert m*m<=n and n%m==0
                A={h:(m if c==1 else h*m) for h in H[i]}
                for h in H[i]:
                    for q in rows[h]:
                        if A[h]%q==0 or leg(A[h],q)!=1: bad+=1; print("bad",n,i,d,h,q)
                sq=[issq(A[h]) for h in H[i]]
                if all(sq): bad+=1; print("both square",n,i,d)
                if any(sq):
                    onesq+=1
                    if not (c==2 and (issq(m) or (m%2==0 and issq(m//2)))): bad+=1; print("square claim",n,i,d)
                cases[c]+=1
    # continue
print("witnesses tested",tested,"bad",bad,"cases",cases,"one-square instances",onesq)
