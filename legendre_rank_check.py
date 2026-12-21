"""Reproducible finite illustration of conditional support uniqueness.
Python 3.10+. No external dependencies. Scope: fixed support patterns, not a global height proof.
"""
import argparse
from collections import Counter
from math import gcd, isqrt
from itertools import combinations

def sieve(n):
    smallest = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if smallest[p] == p:
            for j in range(p*p,n+1,p):
                if smallest[j] == j:
                    smallest[j] = p
    return smallest

def support(n, spf):
    arr=[]
    while n>1:
        p=spf[n]
        arr.append(p)
        while n%p==0:
            n//=p
    return tuple(arr)

def sf(n, spf):
    arr=[]
    while n>1:
        p=spf[n]
        e=0
        while n%p==0:
            n//=p
            e^=1
        if e:
            arr.append(p)
    return tuple(arr)

def chi(a,q):
    # Legendre sign encoded as 0 or 1
    v=pow(a%q,(q-1)//2,q)
    assert v in (1,q-1), (a,q)
    return int(v!=1)

def rank(rows):
    piv={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i in piv: v^=piv[i]
            else: piv[i]=v;break
    return len(piv)

def kernel(rows,n):
    # reduced triangular pivot system; one vector for each free variable
    piv={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i in piv: v^=piv[i]
            else: piv[i]=v;break
    out=[]
    for f in range(n):
        if f in piv: continue
        v=1<<f
        for i in sorted(piv):
            if (v&piv[i]).bit_count()%2: v^=1<<i
        assert all((v&r).bit_count()%2==0 for r in rows)
        out.append(v)
    return out

def matrices(S):
    A={}
    b={}
    for i in range(3):
        A[i]=[]
        b[i]=[]
        for j in range(3):
            if j==i: continue
            for q in S[j]:
                if q==2: continue
                A[i].append(sum(chi(p,q)<<a for a,p in enumerate(S[i])))
                b[i].append(chi(i-j,q))
    return A,b

def two_log(p,q):
    # Discrete log in 2-primary quotient of (Z/qZ)^*.
    k=((q-1)&-(q-1)).bit_length()-1
    odd=(q-1)>>k
    g=2
    while pow(g,(q-1)//2,q)!=q-1:
        g+=1
    a=pow(g,odd,q)
    h=pow(p%q,odd,q)
    z=0
    for j in range(k):
        v=pow(h,1<<(k-j-1),q)
        assert v in (1,q-1)
        if v==q-1:
            z|=1<<j
            h=h*pow(pow(a,1<<j,q),-1,q)%q
    assert h==1 and pow(a,z,q)==pow(p%q,odd,q)
    return z,k

def normalized(row,k):
    row=[a% (1<<k) for a in row]
    while k and not any(a&1 for a in row):
        row=[a//2 for a in row]
        k-=1
    return row,k

def lifted_kernel(rows,n):
    # Parity image of the simultaneous homogeneous 2-power congruences.
    rows=[normalized(a,k) for a,k in rows]
    rows=[(a,k) for a,k in rows if k]
    pivots=[]
    while rows:
        pivot=max(range(len(rows)),key=lambda i:rows[i][1])
        a,k=rows.pop(pivot)
        j=next(i for i,c in enumerate(a) if c&1)
        inv=pow(a[j],-1,1<<k)
        a=[c*inv%(1<<k) for c in a]
        pivots.append((j,sum((c&1)<<i for i,c in enumerate(a))))
        new=[]
        for b,h in rows:
            c=b[j]
            b,h=normalized([u-c*v for u,v in zip(b,a)],h)
            if h: new.append((b,h))
        rows=new
    # The parity equations for pivot variables give the full projection.
    return kernel([row for j,row in pivots],n)

def lifted_matrices(S):
    out={}
    for i in range(3):
        rows=[]
        for j in range(3):
            if i==j: continue
            for q in S[j]:
                if q==2: continue
                k=((q-1)&-(q-1)).bit_length()-1
                rows.append(([two_log(p,q)[0] for p in S[i]],k))
        out[i]=lifted_kernel(rows,len(S[i]))
    return out

PAIRS=((0,1),(0,2),(1,2))

def mulvec(basis, choices):
    v=0
    for a,b in enumerate(basis):
        if choices>>a&1: v^=b
    return v

def dims(S,A,strengthen=True,lifted=None):
    labels=tuple((i,p) for i in range(3) for p in S[i])
    V=[]
    for i in range(3):
        for v in (kernel(A[i],len(S[i])) if lifted is None else lifted[i]):
            V.append(sum(1<<labels.index((i,p)) for a,p in enumerate(S[i]) if v>>a&1))
    if 2 in S[1]:
        a0=sum(1<<k for k,(i,p) in enumerate(labels) if i==0 and p%4==3)
        a2=sum(1<<k for k,(i,p) in enumerate(labels) if i==2 and p%4==3)
        b02=sum(1<<k for k,(i,p) in enumerate(labels) if i in (0,2) and p%8 in (3,5))
        rows=[a0^a2]
        if strengthen: rows.append(b02^a0)
        rows=[sum(((v&r).bit_count()%2)<<j for j,v in enumerate(V)) for r in rows]
        V=[mulvec(V,k) for k in kernel(rows,len(V))]
    E=tuple(sorted(set().union(*S)))
    result=[]
    for i,j in PAIRS:
        proj=[]
        for v in V:
            w=0
            for a,(h,p) in enumerate(labels):
                if h in (i,j) and v>>a&1: w^=1<<E.index(p)
            proj.append(w)
        result.append(rank(proj))
    return tuple(result)

def strip(n,m):
    while (d:=gcd(n,m))>1: n//=d
    return n

def lift_check():
    # Compare elimination to an independent brute-force parity image.
    from itertools import product
    from random import Random
    rng=Random(850)
    count=0
    for _ in range(400):
        n=rng.randrange(1,5)
        rows=[([rng.randrange(8) for j in range(n)],rng.randrange(1,4))
              for t in range(rng.randrange(1,6))]
        mod=1<<max(k for r,k in rows)
        exact=set()
        for v in product(range(mod),repeat=n):
            if all(sum(a*b for a,b in zip(r,v))%(1<<k)==0 for r,k in rows):
                exact.add(sum((a%2)<<j for j,a in enumerate(v)))
        basis=lifted_kernel(rows,n)
        projected={mulvec(basis,k) for k in range(1<<len(basis))}
        assert exact==projected,(rows,exact,projected)
        count+=1
    print('Independent exhaustive small congruence systems checked:',count)

def pell_checks():
    tests=0
    for W in range(2,101):
        U=[0,1]
        for j in range(2,51): U.append(2*W*U[-1]-U[-2])
        for r,s in combinations(range(1,51),2):
            assert gcd(U[r],U[s])==U[gcd(r,s)]
            assert strip(U[s],(W*W-1)*U[r])>1,(W,r,s)
            tests+=1
    print('Pell Y-coordinate index pairs checked:',tests)

def run(N):
    spf=sieve(N+2)
    stats=Counter()
    examples=[]
    for x in range(1,N+1):
        S=tuple(support(x+i,spf) for i in range(3))
        A,b=matrices(S)
        F=tuple(set(sf(x+i,spf)) for i in range(3))
        for i in range(3):
            v=sum(1<<a for a,p in enumerate(S[i]) if p in F[i])
            assert all((v&r).bit_count()%2==c for r,c in zip(A[i],b[i]))
        if x%2:
            a=lambda s:sum(p%4==3 for p in s)%2
            c=lambda s:sum(p%8 in (3,5) for p in s)%2
            assert a(F[0])^a(F[2])==1
            assert c(F[0])^c(F[2])^a(F[0])==1
        old=dims(S,A,False)
        d=dims(S,A,True)
        dmin=min(d)
        L=lifted_matrices(S)
        for i in range(3):
            assert all((v&r).bit_count()%2==0 for v in L[i] for r in A[i])
        dl=dims(S,A,True,L)
        assert all(a<=b for a,b in zip(dl,d))
        stats['lifted_any_pair_unique']+=(min(dl)==0)
        stats['lift_improves_min_dimension']+=(min(dl)<dmin)
        stats['lifted_all_three_composite_support_unique']+=(min(map(len,S))>=2 and min(dl)==0)
        assert all(0<=a<=b for a,b in zip(d,old))
        stats['total']+=1
        stats['endpoint_only_unique']+=(old[1]==0)
        stats['any_pair_unique']+=(dmin==0)
        stats['all_three_composite_support']+=(min(map(len,S))>=2)
        stats['all_three_composite_support_unique']+=(min(map(len,S))>=2 and dmin==0)
        stats['extra_mod8_improves_min_dimension']+=(dmin<min(old))
        stats['adjacent_pair_needed_for_uniqueness']+=(d[1]>0 and dmin==0)
        stats['odd_starts_unique' if x%2 else 'even_starts_unique']+=(dmin==0)
        stats['min_dimension_'+str(dmin)]+=1
        if d[1]>0 and dmin==0 and min(map(len,S))>=2 and len(examples)<10:
            examples.append((x,S,d))
    for k in sorted(stats): print(k,stats[k])
    print("First examples with >=2 distinct primes per coordinate, endpoint dimension positive, and an adjacent pair dimension zero:")
    for e in examples: print(e)

def example_checks():
    cases=[
        (114,((2,3,19),(5,23),(2,29)),(1,1,0)),
        (10**14,((2,5),(29,101,281,121499449),(2,3,89,251,746079353)),(0,0,0)),
    ]
    for x,S,expected in cases:
        for i in range(3):
            n=x+i
            for p in S[i]:
                assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
                assert n%p==0
                while n%p==0: n//=p
            assert n==1
        A,_=matrices(S)
        basic=dims(S,A)
        lifted=dims(S,A,True,lifted_matrices(S))
        assert lifted==expected and min(lifted)==0
        print('Certified example:',x,'supports',S,'basic dimensions',basic,'lifted dimensions',lifted)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--limit',type=int,default=100000)
    lift_check()
    pell_checks()
    run(p.parse_args().limit)
    example_checks()
