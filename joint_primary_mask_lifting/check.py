"""Joint primary mask lifting and exact local valuation/unit cosets."""
import sys
from pathlib import Path
from math import gcd,prod
from itertools import product
from functools import lru_cache
import random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"saturated_order_certificates"))
from check import (val,sylow,logdigit,eye,matmul,evaluate,spf,support,high_support)

CAP=50000
DEGREES=((2,3),(3,2),(5,2),(7,1),(11,1),(13,1))

def decomp(rows,l,H,n):
    """Return column transform V and pivot valuations; verify diagonal identity."""
    m=l**H;k=len(rows)
    B=[list(row) for row in rows];U=eye(k);V=eye(n);piv=[]
    for t in range(min(k,n)):
        v,i,j=min((val(B[a][b],l,H),a,b) for a in range(t,k) for b in range(t,n))
        if v==H:break
        B[i],B[t]=B[t],B[i];U[i],U[t]=U[t],U[i]
        for mat in (B,V):
            for row in mat:row[j],row[t]=row[t],row[j]
        p=l**v;z=pow(B[t][t]//p,-1,m)
        for mat in (B,U):mat[t]=[x*z%m for x in mat[t]]
        for i in range(t+1,k):
            assert B[i][t]%p==0
            z=B[i][t]//p
            for mat in (B,U):mat[i]=[(a-z*b)%m for a,b in zip(mat[i],mat[t])]
        for j in range(t+1,n):
            assert B[t][j]%p==0
            z=B[t][j]//p
            for mat in (B,V):
                for row in mat:row[j]=(row[j]-z*row[t])%m
        piv.append(v)
    if k:
        assert matmul(matmul(U,rows,m),V,m)==B
        assert all(B[i][j]==(l**piv[i] if i==j and i<len(piv) else 0)
                   for i in range(k) for j in range(n))
    return piv,V

def project(rows,l,H,n,k,cap=CAP):
    assert H>=k
    L=l**k
    piv,V=decomp(rows,l,H,n)
    steps=[l**min(k,H-v) for v in piv]+[1]*(n-len(piv))
    count=prod(L//a for a in steps)
    if count>cap:return None
    return [tuple(sum(V[i][j]*w[j] for j in range(n))%L for i in range(n))
            for w in product(*(range(0,L,a) for a in steps))]

def masks_at(S,union,l,k):
    ps=sorted(S)
    qs=[q for q in sorted(union-S) if q>2 and (q-1)%l==0]
    logs=[([logdigit(p,q,l) for p in ps],sylow(q,l)[0]) for q in qs]
    H=max([k]+[h for _,h in logs])
    rows=[[x*l**(H-h)%l**H for x in d] for d,h in logs]
    return project(rows,l,H,len(ps),k)

@lru_cache(maxsize=20000)
def cosets(q,s,L):
    Q=q**s
    if Q==1:return (0,)
    U=[u for u in range(1,Q) if u%q]
    H={pow(u,L,Q) for u in U}
    out=[-1]*Q
    for u in U:
        if out[u]!=-1:continue
        for h in H:out[u*h%Q]=u
    assert all(out[u]!=-1 for u in U)
    return tuple(out)

@lru_cache(maxsize=1000)
def residues(q,s,i):
    Q=q**s
    out=[]
    for m in range(Q):
        y=(m+i)%Q
        t=val(y,q,s)
        out.append((t,y//q**t))
    return tuple(out)

def mask_bits(N,i,ps,z,q,s,L):
    Q=q**s;a=N+i
    v=val(a,q)
    own=q in ps
    assert own==(v>0)
    if own:
        want=(v+z[ps.index(q)])%L
        ts=[t for t in range(1,s) if t%L==want]
    else:ts=[0]
    units={}
    for t in ts:
        mod=q**(s-t)
        aunit=a//q**v
        w=aunit%mod
        for p,e in zip(ps,z):
            if p!=q:w=w*pow(p,e,mod)%mod
        table=cosets(q,s-t,L)
        units[t]=(table,table[w])
    bits=0
    for m,(t,u) in enumerate(residues(q,s,i)):
        if (own and t==s) or (t in units and units[t][0][u]==units[t][1]):
            bits|=1<<m
    return bits

MOD_LIMIT=256
def prime_list(limit):
    s=spf(limit)
    return [p for p in range(2,limit) if s[p]==p]
PRIMES=prime_list(200)
def moduli(union,L):
    out=[]
    for q in PRIMES:
        s=1
        while q**(s+1)<=MOD_LIMIT:s+=1
        phi=(q-1)*q**(s-1)
        if q in union:
            if s==1:continue
        elif gcd(phi,L)==1:continue
        out.append((q,s))
    # Prefer strong power cosets, then support prime powers.
    return sorted(out,key=lambda a:(-gcd((a[0]-1)*a[0]**(a[1]-1),L),a[0] not in union,a[0]))

def triples_at(S,union,l,k,parents):
    L=l**k
    masks=[masks_at(s,union,l,k) for s in S]
    if any(v is None for v in masks):return None
    if parents is None:
        if prod(map(len,masks))>CAP:return None
        return [v for v in product(*masks) if sum(any(x%l for x in z) for z in v)>=2]
    old=L//l
    groups=[]
    for ms in masks:
        g={}
        for z in ms:g.setdefault(tuple(x%old for x in z),[]).append(z)
        groups.append(g)
    count=0;plans=[]
    for par in parents:
        lists=[g.get(z,[]) for g,z in zip(groups,par)]
        c=prod(map(len,lists))
        count+=c
        if count>CAP:return None
        if c:plans.append(lists)
    return [z for vs in plans for z in product(*vs)]

def filter_level(N,S,l,k,parents=None):
    union=set.union(*S); L=l**k
    tr=triples_at(S,union,l,k,parents)
    if tr is None:return None,None
    stats=[len(tr)]
    ps=[sorted(s) for s in S]
    last=None
    for q,s in moduli(union,L):
        if not tr:break
        maps=[{z:mask_bits(N,i-1,p,z,q,s,L) for z in {a[i] for a in tr}}
              for i,p in enumerate(ps)]
        tr=[a for a in tr if maps[0][a[0]]&maps[1][a[1]]&maps[2][a[2]]]
        if len(tr)!=stats[-1]:stats.append(len(tr));last=(q,s)
    return tr,(stats,last)

def certificate(N,S):
    # First level for all degrees, then lift only surviving complete triples.
    first=[]
    for l,kmax in DEGREES:
        r,stats=filter_level(N,S,l,1)
        if r==[]:return ("first",l,1,stats)
        if r is not None and kmax>1:first.append((l,kmax,r))
    for l,kmax,r in first:
        for k in range(2,kmax+1):
            r,stats=filter_level(N,S,l,k,r)
            if r==[]:return ("lift",l,k,stats)
            if r is None:break
    return None

def cube_coeffs(N,S,z):
    return [prod(p**((val(N+i-1,p)+r)%3) for p,r in zip(sorted(S[i]),z[i]))
            for i in range(3)]

def small_thue_witness(N,S,z):
    """External input: Bennett--Pink--Rabai, 2013, Thm 1.4.
    Only distinct positive coefficient pairs outside the explicit cubic exceptions."""
    A=cube_coeffs(N,S,z)
    exception={(1,2),(1,3),(2,5)}
    for i in range(3):
        for j in range(i+1,3):
            a,b=A[i],A[j]
            if not (0<abs(b-a)<=3) or tuple(sorted((a,b))) in exception or gcd(a,b)!=1:
                continue
            # (1,1) already solves the inequality. By the theorem it is
            # the unique positive solution; actual entries must equal a,b.
            if b-a!=j-i:return (i,j,a,b,"wrong gap")
            M=a-i+1
            if M<2:return (i,j,a,b,"nonpositive")
            from sympy import factorint
            if any(set(map(int,factorint(M+t)))!=S[t+1] for t in (-1,0,1)):
                return (i,j,a,b,"forced center lacks support")
    return None

def tests():
    rng=random.Random(850)
    count=0
    for l,H,n in ((2,3,3),(3,2,2),(5,2,2),(2,2,2)):
        m=l**H
        for _ in range(25):
            rows=[[rng.randrange(m) for j in range(n)] for i in range(rng.randrange(1,4))]
            solutions=[z for z in product(range(m),repeat=n)
                       if all(sum(a*b for a,b in zip(row,z))%m==0 for row in rows)]
            for k in range(1,H+1):
                want={tuple(x%l**k for x in z) for z in solutions}
                got=project(rows,l,H,n,k)
                assert len(got)==len(set(got)) and set(got)==want
                count+=1
    print("full higher digit projection audits",count)
    # Independent brute oracle at every residue, no coset labeling.
    s=spf(500)
    cases=0
    for a in range(2,100):
        ps=sorted(support(a,s))
        for i in (-1,0,1):
            N=a-i
            for q,h in ((2,5),(3,3),(5,2),(7,1),(13,1)):
                Q=q**h
                for L in (2,4,8,3,9,5):
                    z=tuple(rng.randrange(L) for _ in ps)
                    got=mask_bits(N,i,ps,z,q,h,L)
                    v=val(a,q)
                    for m in range(Q):
                        y=(m+i)%Q;t=val(y,q,h)
                        own=q in ps
                        if t==h:want=own
                        elif (t>0)!=own:want=False
                        elif own and t%L!=(v+z[ps.index(q)])%L:want=False
                        else:
                            mod=q**(h-t)
                            w=a//q**v
                            for p,e in zip(ps,z):
                                if p!=q:w=w*pow(p,e,mod)%mod
                            u=y//q**t
                            want=any(w*pow(b,L,mod)%mod==u for b in range(1,mod) if b%q)
                        assert bool(got>>m&1)==want
                    cases+=1
    print("independent local bitset audits",cases)

def main():
    global PRIMES,MOD_LIMIT,DEGREES
    tests()
    s=spf(10001)
    count0=count1=count2=0;surv=[];examples={}
    for N in range(3,10001):
        S=[support(v,s) for v in (N-1,N,N+1)]
        flags,_=evaluate(S)
        if flags[2]:count0+=1;continue
        r=certificate(N,S)
        if r is None:surv.append(N)
        elif r[0]=="first":count1+=1;examples.setdefault(("first",r[1]),(N,r))
        else:count2+=1;examples.setdefault(("lift",r[1],r[2]),(N,r))
    print("rank/first-level/higher-level/new survivor counts",count0,count1,count2,len(surv))
    print("first examples",examples)
    print("first residuals",surv[:15])
    # Individual high starts, no interval claim. Reuse the earlier certified
    # factorization routine, and try only those surviving saturated rank.
    hcount=0;hcert=0
    for j in range(1,121):
        N=10**22+9301*j+17
        S=high_support(N)
        if S is None:continue
        flags,_=evaluate(S)
        if flags[2]:continue
        hcount+=1
        r=certificate(N,S)
        if r:
            hcert+=1
            print("HIGH joint certificate",N,S,r)
            if r[0]=="lift":break
    print("high sample rank survivors tried/certified",hcount,hcert)
    MOD_LIMIT=4096
    PRIMES=prime_list(2000)
    DEGREES=((2,5),(3,4),(5,3),(7,2),(11,2),(13,2),(17,1),(19,1),(23,1))
    for N in surv:
        S=[support(v,s) for v in (N-1,N,N+1)]
        result=certificate(N,S)
        print("focused residual",N,result)
        if result is None:
            r,stats=filter_level(N,S,3,1)
            if N==415:
                expected={((1,2,0),(1,2),(2,0)),((2,2,2),(1,1),(2,2)),((2,2,2),(1,2),(2,0))}
                assert r is not None and set(r)==expected
                evidence=[(cube_coeffs(N,S,z),small_thue_witness(N,S,z)) for z in r]
                assert all(w is not None for A,w in evidence)
                print("focused cubic Thue certificates",N,evidence)
    print("PASS")
if __name__=="__main__":
    main()
