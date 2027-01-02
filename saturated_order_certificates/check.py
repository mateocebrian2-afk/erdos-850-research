"""Exact l-primary certificates for arbitrary fixed supports.
All group logarithms and row certificates are checked."""
from math import gcd
from functools import lru_cache
from itertools import product
import random
from sympy import factorint

def val(n,l,H=None):
    if n==0:
        assert H is not None
        return H
    k=0
    while n%l==0:
        n//=l;k+=1
    return k

@lru_cache(maxsize=200000)
def sylow(q,l):
    h=val(q-1,l)
    if not h: return None
    m=l**h; co=(q-1)//m
    for a in range(2,q):
        g=pow(a,co,q)
        if pow(g,m//l,q)!=1:
            break
    assert pow(g,m,q)==1 and pow(g,m//l,q)!=1
    g1=pow(g,m//l,q)
    digits={pow(g1,j,q):j for j in range(l)}
    assert len(digits)==l
    return h,m,co,g,digits

@lru_cache(maxsize=500000)
def logdigit(p,q,l):
    h,m,co,g,digits=sylow(q,l)
    w=pow(p,co,q)
    d=0
    for j in range(h):
        wj=pow(w*pow(g,-d,q)%q,l**(h-j-1),q)
        d+=digits[wj]*l**j
    assert 0<=d<m and pow(g,d,q)==w
    return d

def rankmod(a,l,n):
    b=[[x%l for x in row] for row in a]
    k=0
    for j in range(n):
        p=next((i for i in range(k,len(b)) if b[i][j]),None)
        if p is None: continue
        b[p],b[k]=b[k],b[p]
        inv=pow(b[k][j],-1,l)
        b[k]=[x*inv%l for x in b[k]]
        for i in range(k+1,len(b)):
            z=b[i][j]
            b[i]=[(x-z*y)%l for x,y in zip(b[i],b[k])]
        k+=1
    return k

def matmul(a,b,m):
    return [[sum(x*y for x,y in zip(row,col))%m for col in zip(*b)] for row in a]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def diagonalize(rows,l,H,n):
    """U B V = diagonal mod l^H, via invertible elementary operations.
    Returns pivot valuations and a directly checkable certificate of full rank."""
    m=l**H
    k=len(rows)
    B=[list(row) for row in rows];U=eye(k);V=eye(n)
    piv=[]
    for t in range(min(k,n)):
        v,i,j=min((val(B[i][j],l,H),i,j) for i in range(t,k) for j in range(t,n))
        if v==H: break
        B[i],B[t]=B[t],B[i];U[i],U[t]=U[t],U[i]
        for mat in (B,V):
            for row in mat:
                row[j],row[t]=row[t],row[j]
        p=l**v
        assert B[t][t]%p==0
        z=pow(B[t][t]//p,-1,m)
        for mat in (B,U):
            mat[t]=[x*z%m for x in mat[t]]
        assert B[t][t]==p
        for i in range(t+1,k):
            assert B[i][t]%p==0
            z=B[i][t]//p
            for mat in (B,U):
                mat[i]=[(x-z*y)%m for x,y in zip(mat[i],mat[t])]
        for j in range(t+1,n):
            assert B[t][j]%p==0
            z=B[t][j]//p
            for mat in (B,V):
                for row in mat: row[j]=(row[j]-z*row[t])%m
        piv.append(v)
    # Verify both the actual diagonal identity and all pivot values.
    if k:
        assert matmul(matmul(U,rows,m),V,m)==B
        assert all(B[i][j]==(l**piv[i] if i==j and i<len(piv) else 0)
                   for i in range(k) for j in range(n))
    free=[tuple(V[i][j]%l for i in range(n)) for j in range(len(piv),n)]
    # Nonzero pivots force all pivot coordinates of the transformed kernel to
    # zero modulo l; free columns give independent projected kernel vectors.
    if k:
        assert all(all(sum(rows[i][a]*V[a][j] for a in range(n))%m==0
                       for i in range(k)) for j in range(len(piv),n))
    assert rankmod(free,l,n)==len(free)
    cert=None
    if len(piv)==n:
        cert=[[sum(V[i][j]*l**(H-1-piv[j])*U[j][a] for j in range(n))%m
               for a in range(k)] for i in range(n)]
        want=[[l**(H-1)*int(i==j) for j in range(n)] for i in range(n)]
        assert matmul(cert,rows,m)==want
    return len(piv),free,cert

def pos_rank(S,other,l):
    # The odd moduli not in the position are genuine units.
    qs=[q for q in sorted(other-S) if q>2 and (q-1)%l==0]
    ps=sorted(S); n=len(ps)
    if not qs: return (0,0,0,None)
    logs=[([logdigit(p,q,l) for p in ps],sylow(q,l)[0]) for q in qs]
    H=max(h for d,h in logs)
    ambient=rankmod([d for d,h in logs],l,n)
    normalized=[]
    for d,h in logs:
        s=min(val(x,l,h) for x in d)
        if s<h: normalized.append([x//l**s for x in d])
    relative=rankmod(normalized,l,n)
    rows=[[x*l**(H-h)%l**H for x in d] for d,h in logs]
    rank,free,cert=diagonalize(rows,l,H,n)
    assert ambient<=relative<=rank
    return (ambient,relative,rank,(qs,ps,H,rows,cert) if cert else None)

LS=(2,3,5,7,11,13)
def evaluate(S):
    union=set.union(*S)
    first=[False]*3
    witness=[None]*3
    for l in LS:
        ranks=[pos_rank(s,union,l) for s in S]
        for k in range(3):
            inds=[i for i in range(3) if ranks[i][k]==len(S[i])]
            if len(inds)>=2:
                first[k]=True
                if witness[k] is None: witness[k]=(l,inds,ranks)
    return first,witness

def spf(n):
    s=list(range(n+1))
    for p in range(2,int(n**.5)+1):
        if s[p]==p:
            for j in range(p*p,n+1,p):
                if s[j]==j:s[j]=p
    return s
def support(n,s):
    out=set()
    while n>1:
        p=s[n];out.add(p)
        while n%p==0:n//=p
    return out

# Deterministic primality of factors below 2^64 (standard seven-base MR).
def prime64(n):
    if n<2 or n>=2**64:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a%=n
        if not a:continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

@lru_cache(maxsize=10000)
def prove_prime(p):
    # MR is only a prescreen; certify by complete factorization of p-1
    # and Lucas primality criterion recursively.
    if p==2:return True
    if not prime64(p):return False
    f={int(q):int(e) for q,e in factorint(p-1,limit=100000).items()}
    if prodpow(f)!=p-1 or not all(prove_prime(q) for q in f):return False
    return any(pow(a,p-1,p)==1 and
               all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in f)
               for a in range(2,min(p,100)))

def high_support(N):
    ss=[]
    for v in (N-1,N,N+1):
        f={int(p):int(e) for p,e in factorint(v,limit=100000).items()}
        if not all(prove_prime(p) for p in f):return None
        assert prodpow(f)==v
        ss.append(set(f))
    return ss

def prodpow(f):
    v=1
    for p,e in f.items():v*=p**e
    return v

def main():
    # Exhaustive projection audits against independent enumeration.
    rng=random.Random(850)
    count=0
    for l,H,n in ((2,2,2),(2,3,3),(3,2,2),(5,2,2),(3,1,3)):
        m=l**H
        for _ in range(40):
            rows=[[rng.randrange(m) for j in range(n)] for i in range(rng.randrange(1,5))]
            rank,free,cert=diagonalize(rows,l,H,n)
            actual={tuple(zj%l for zj in z) for z in product(range(m),repeat=n)
                    if all(sum(a*b for a,b in zip(row,z))%m==0 for row in rows)}
            predicted={tuple(sum(c*v[j] for c,v in zip(cs,free))%l for j in range(n))
                       for cs in product(range(l),repeat=len(free))}
            assert actual==predicted
            count+=1
    for l in LS:
        rows=[[1,1],[1,1+l]]
        assert rankmod(rows,l,2)==1
        assert diagonalize(rows,l,2,2)[0]==2
    print("exact kernel projection audits",count)
    s=spf(10001)
    counts=[0,0,0]; first_relative=None;first_saturated=None
    for N in range(3,10001):
        S=[support(v,s) for v in (N-1,N,N+1)]
        flags,w=evaluate(S)
        counts=[x+int(y) for x,y in zip(counts,flags)]
        if flags[1] and not flags[0] and first_relative is None:
            first_relative=(N,S,w[1])
        if flags[2] and not flags[1] and first_saturated is None:
            first_saturated=(N,S,w[2])
    print("10k support starts, ambient/relative/saturated exclusions",counts)
    print("first relative-only",first_relative)
    print("first saturation-only",first_saturated)
    # Explicit high starts, only report exact prime factorization witnesses.
    # Deterministic offsets, not a purported interval exclusion.
    hcounts=[0,0,0]
    accepted=0
    for j in range(1,81):
        N=10**22+9301*j+17
        S=high_support(N)
        if S is None:continue
        accepted+=1
        flags,w=evaluate(S)
        hcounts=[x+int(y) for x,y in zip(hcounts,flags)]
        if flags[2] and not flags[0]:
            print("HIGH new relative/saturated certificate",N,S,flags,w[2])
            if not flags[1]: break
    print("high sample verified input count",accepted,"counts",hcounts)
    print("PASS")
if __name__=="__main__":
    main()
