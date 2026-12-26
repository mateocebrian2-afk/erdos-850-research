"""Independent checks for COMMON_GAP.md (Claude review)."""
import random
from math import gcd, comb
random.seed(89)
def facs(n):
    f={};d=2
    while d*d<=n:
        while n%d==0:f[d]=f.get(d,0)+1;n//=d
        d+=1
    if n>1:f[n]=f.get(n,0)+1
    return f
# 1. Bounds (1), (2), (3) and identity (4) on random pairs (any pairs, not only matches),
#    skipping the zero cases that the note excludes by matching.
cnt=skip=0
for _ in range(60000):
    N=random.randrange(11,10**5);M=random.choice([random.randrange(N+1,N*N+2*N),random.randrange(N+1,3*N),random.randrange(N*N,N**3)])
    X=(N-1,N,N+1);Y=(M-1,M,M+1)
    g=[gcd(x,y) for x,y in zip(X,Y)];t,rem=divmod(2*(M-N),g[0]*g[1]*g[2]);assert rem==0 and t>0
    for i in range(3):
        j,k=[l for l in range(3) if l!=i];x,y=X[i],Y[i]
        G=gcd(x*x,y);H,F=x*x//G,y//G
        P=g[j]*g[k];a,b=x//g[i],y//g[i];Q=x//gcd(g[i],b)
        assert H==a*Q and Q*Q>=H and t*P*Q==2*(x*F-H)
        Dj=X[j]//gcd(X[j],Y[j]**2);Dk=X[k]//gcd(X[k],Y[k]**2);D=Dj*Dk
        assert D*P*P>=X[j]*X[k]
        prodz=[(l-i)*(H+(l-i)*F) for l in (j,k)]
        if 0 in prodz: skip+=1;continue
        assert P<=abs(prodz[0]*prodz[1])<=2*(H+2*F)**2
        assert 16**5*F**8*D**5>min(x*x*t**8,x**4)
        if y<=x*x: assert 16**5*F**8*D**5>x*x*t**8
        if F==1: assert D>t*t and D**5*16**5>x**2*t**8
        cnt+=1
print("bounds (1)-(3), (4)-(6) on random pairs:",cnt,"position tests, zero cases skipped",skip)
# 2. Pell facts for q^2+1 (section 3): Z == 1 mod each prime of q; X/q has valuation v_p(m) at p|q.
c=0
for q in range(2,301):
    D=q*q+1;Xp,Zp=q,1;Xc,Zc=q,1
    for m in range(1,40,2):
        if m>1:
            for _ in range(2):Xc,Zc=q*Xc+D*Zc,Xc+q*Zc
        assert Xc*Xc-D*Zc*Zc==-1 and Xc%q==0
        for p in facs(q):
            assert Zc%p==1%p
            vm=0;mm=m
            while mm%p==0:mm//=p;vm+=1
            v=0;s=Xc//q
            while s%p==0:s//=p;v+=1
            assert v==vm
        c+=1
print("Pell odd powers checked:",c)
# 3. omega(t+1) argument: residues of R_-, R_+ mod t and their primes dividing t+1, for random N, t.
c=0
for _ in range(20000):
    N=random.randrange(3,10**6);t=random.randrange(1,10**4)
    Rm=1+t*N*(N+1)//2;Rp=1+t*N*(N-1)//2
    assert Rm%t==1%t and Rp%t==1%t
    for p in (3,5,7,11,13):
        if Rm%p==0 and (N-1)%p==0: assert (t+1)%p==0
        if Rp%p==0 and (N+1)%p==0: assert (t+1)%p==0
    c+=1
print("ratio congruences checked:",c)
