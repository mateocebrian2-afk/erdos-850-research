"""Generate and check bounds on M via prime-power congruences, Python 3.10+."""
import sys,json
from math import gcd,prod
from functools import cache
assert __debug__
D=int(sys.argv[1]) if len(sys.argv)>1 else 24
assert D==24
Z=1<<D
@cache
def factors(n):
    a=[]
    p=2
    while p*p<=n:
        if n%p==0:
            a.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:a.append(n)
    return a
@cache
def primes(c):
    return [l for l in range(2,c+1) if factors(l)==[l]]

def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**i*x*det([b[:i]+b[i+1:] for b in A[1:]])for i,x in enumerate(A[0]) if x)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def gram(A):
    n=len(A)
    m=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            t=dot(A[i],A[j])
            for s in range(j):
                t=(t*m[s][s]-m[i][s]*m[j][s])//(m[s-1][s-1] if s else 1)
            m[i][j]=t
    return m
def reduce(A):
    n=len(A)
    k=1
    m=gram(A)
    while k<n:
        for i in range(k-1,-1,-1):
            d=m[i][i]
            q=(2*m[k][i]+d)//(2*d)
            if q:
                A[k]=[x-q*y for x,y in zip(A[k],A[i])]
                for j in range(i+1):m[k][j]-=q*m[i][j]
        if 4*(m[k][k]*(m[k-2][k-2] if k>=2 else 1)+m[k][k-1]**2)>=3*m[k-1][k-1]**2:
            k+=1
        else:
            A[k],A[k-1]=A[k-1],A[k]
            m=gram(A)
            k=max(1,k-1)
    return A
def lattice(u,Q):
    n=len(u)
    j=next(i for i,v in enumerate(u) if gcd(v,Q)==1)
    inv=pow(u[j],-1,Q)
    T=[]
    for i in range(n):
        a=[0]*n
        a[i]=1
        a[j]=Q if i==j else (-u[i]*inv)%Q
        T.append(a)
    return reduce(T)

@cache
def quotient(x,l,r):
    Q=l**r
    v=pow(x,(l-1)*(Q//l),Q**2)
    assert v%Q==1
    return (v-1)//Q

@cache
def cert(B,bases,l):
    n=len(bases)
    r=2
    while (l**r).bit_length()<=n*(B+5):r+=1
    for _ in range(10):
        Q=l**r
        v=[(quotient(x,l,r)-quotient(y,l,r))%Q for x,y in bases]
        h=gcd(Q,*v)
        if h<Q:
            A=lattice([c//h for c in v],Q//h)
            assert abs(det(A))==Q//h and all(dot(row,v)%Q==0 for row in A)
            m=gram(A)
            if all(m[i][i]>n*(1<<(2*B))*(m[i-1][i-1] if i else 1) for i in range(n)):
                return r,A
        r+=5
    raise ArithmeticError((B,bases,l))

def limit(B,g,q,d,l):
    P=[p for p in factors(g) if p!=q and p!=l]
    if not P:return 1,0,[]
    x=g//gcd(g,d)
    y=d//gcd(g,d)
    bases=[(p,1) for p in P]
    for p in P:
        assert y%p
        while x%p==0:x//=p
    if x!=y:bases.append((x,y))
    assert all(X%l and Y%l for X,Y in bases)
    r,A=cert(B,tuple(bases),l)
    return r+int(l==d==2),r,A

def cap(g,q,B,f):
    C=(2<<(D//2))//g
    best=1
    for d in (1,2):
        weights={}
        for l in primes(C):
            if l==2:
                if (g+d)%2 or g%4==0:continue
            elif g%l==0:continue
            v,r,A=limit(B,g,q,d,l)
            if A:
                f.write(json.dumps([B,g,q,d,l,r,A],separators=(',',':'))+'\n')
            weights[l]=l**v
        for c in range(2,C+1):
            if all(l in weights for l in factors(c)):
                best=max(best,prod(weights[l] for l in factors(c)))
    return (192*Z**2*C*best**2).bit_length()

with open("lattices.jsonl","w") as f,open("caps.txt","w") as out:
    count=0
    mx=[0,0]
    for g in range(2,1<<(D//2)):
        if len(factors(g))<2:continue
        for q in factors(g):
            first=cap(g,q,90,f)
            assert first<16000
            last=cap(g,q,16,f)
            mx=[max(mx[0],first),max(mx[1],last)]
            count+=1
            print(g,q,last,file=out)
    print("D",D,"cases",count,"maximum bit bounds",*mx)
    print("distinct successful lattice reductions",cert.cache_info().misses)
