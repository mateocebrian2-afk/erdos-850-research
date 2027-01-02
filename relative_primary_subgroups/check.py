"""Exact relative subgroups and selected-primary affine exponent lattices."""
import sys,importlib.util
from pathlib import Path
from math import gcd,lcm,prod
from itertools import product
from functools import reduce
import random

root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("hard272",root/"eighth_power_fiber_closure"/"check.py")
hard=importlib.util.module_from_spec(spec);spec.loader.exec_module(hard)
lift=hard.lift
N=hard.N; S=hard.S

def structure(ps,union,r,k):
    qs=[q for q in sorted(union-set(ps)) if q>2 and (q-1)%r==0]
    logs=[([lift.logdigit(p,q,r) for p in ps],lift.sylow(q,r)[0]) for q in qs]
    H=max([k]+[h for _,h in logs])
    rows=[[x*r**(H-h)%r**H for x in d] for d,h in logs]
    return from_rows(rows,r,H,len(ps),k),qs,rows

def from_rows(rows,r,H,n,k):
    assert H>=k
    piv,V=lift.decomp(rows,r,H,n)
    L=r**k;m=r**H
    steps=[r**min(k,H-v) for v in piv]+[1]*(n-len(piv))
    reps={}
    if k:
        for w in product(*(range(0,L,a) for a in steps)):
            z=tuple(sum(V[i][j]*w[j] for j in range(n)) for i in range(n))
            key=tuple(x%L for x in z)
            assert all(sum(a*b for a,b in zip(row,z))%m==0 for row in rows)
            assert key not in reps
            reps[key]=z
    else:reps[(0,)*n]=(0,)*n
    st=[r**max(k,H-v) for v in piv]+[L]*(n-len(piv))
    generators=[tuple(V[i][j]*st[j] for i in range(n)) for j in range(n)]
    generators += [tuple(m*int(i==j) for i in range(n)) for j in range(n)]
    assert all(all(sum(a*b for a,b in zip(row,z))%m==0 for row in rows)
               for z in generators)
    assert all(all(x%L==0 for x in z) for z in generators)
    return H,reps,generators

def subgroup_order(logs,ph,gens):
    t=ph
    for z in gens:t=gcd(t,sum(a*b for a,b in zip(logs,z))%ph)
    return ph//t

def audit_affine():
    rng=random.Random(850);count=0
    for r,H,k,h,n in ((2,2,1,3,2),(2,3,2,2,3),(3,2,1,2,2),(3,1,0,2,2)):
        mod=r**H;ph=r**h;Q=r**max(H,h,k);L=r**k
        for _ in range(30):
            rows=[[rng.randrange(mod) for _ in range(n)] for _ in range(rng.randrange(1,4))]
            logs=[rng.randrange(ph) for _ in range(n)]
            _,reps,gens=from_rows(rows,r,H,n,k)
            actual={}
            for z in product(range(Q),repeat=n):
                if all(sum(a*b for a,b in zip(row,z))%mod==0 for row in rows):
                    key=tuple(x%L for x in z)
                    actual.setdefault(key,set()).add(sum(a*b for a,b in zip(logs,z))%ph)
            size=subgroup_order(logs,ph,gens);step=ph//size
            pred={key:{(sum(a*b for a,b in zip(logs,z))+step*j)%ph for j in range(size)}
                  for key,z in reps.items()}
            assert actual==pred,(r,H,k,h,rows,logs,actual,pred)
            count+=1
    print("affine primary image brute audits",count)
    # Independent CRT composition of two selected primary constraints.
    for _ in range(60):
        A=[[rng.randrange(4) for _ in range(2)] for i in range(2)]
        B=[[rng.randrange(9) for _ in range(2)] for i in range(2)]
        a=[rng.randrange(4) for _ in range(2)]
        b=[rng.randrange(9) for _ in range(2)]
        _,ra,ga=from_rows(A,2,2,2,1)
        _,rb,gb=from_rows(B,3,2,2,0)
        sa=subgroup_order(a,4,ga);sb=subgroup_order(b,9,gb)
        stepA=4//sa;stepB=9//sb
        actual={}
        for z in product(range(36),repeat=2):
            if all(sum(x*y for x,y in zip(row,z))%4==0 for row in A) and all(sum(x*y for x,y in zip(row,z))%9==0 for row in B):
                key=tuple(x%2 for x in z)
                actual.setdefault(key,set()).add((sum(x*y for x,y in zip(a,z))%4,sum(x*y for x,y in zip(b,z))%9))
        pred={key:{((sum(x*y for x,y in zip(a,z))+j*stepA)%4,t*stepB%9)
                   for j in range(sa) for t in range(sb)} for key,z in ra.items()}
        assert actual==pred
    print("independent two-primary CRT image audits",60)

def factor(n,spf):
    out=[]
    while n>1:
        p=spf[n];ph=1
        while n%p==0:n//=p;ph*=p
        out.append((p,ph))
    return out

def order(p,q,f):
    h=q-1
    for r,_ in f:
        while h%r==0 and pow(p,h//r,q)==1:h//=r
    return h

def safe(q,ds):
    a,b,c=ds;D=a*b*c;l=lcm(a,b,c)
    A=a+b+c-3
    B=(a-1)*(b-1)+(a-1)*(c-1)+(b-1)*(c-1)
    C=(a-1)*(b-1)*(c-1)
    E=B+2*C+1-D//l
    K=2+2*A+B+D//l
    assert E>=0 and K>=3
    return q>K and (q-K)**2>E*E*q

def scan(L,parents,mode,limit):
    k=L.bit_length()-1
    union={p for s in S for p in s}
    rset=() if mode=="plain" else (2,) if mode=="primary2" else (2,5)
    sts=[{r:structure(s,union,r,k if r==2 else 0)[0] for r in rset} for s in S]
    tr=list(parents);spf=lift.spf(limit);primes=[q for q in range(5,limit+1) if spf[q]==q]
    tests=skipped=0;stats=[]
    for q in primes:
        if q in union:continue
        f=factor(q-1,spf)
        raw=[lcm(*(order(p%q,q,f) for p in s)) for s in S]
        if mode=="plain":h=[u//gcd(u,L) for u in raw];E=None
        else:
            h=[1]*3
            ph2=1
            for r,ph in f:
                if r==2:ph2=ph
                for i,s in enumerate(S):
                    if r not in rset or sts[i][r][0]==0:h[i]*=gcd(raw[i],ph);continue
                    logs=[lift.logdigit(p,q,r) for p in s]
                    h[i]*=subgroup_order(logs,ph,sts[i][r][2])
            co=(q-1)//ph2
            E=(co*pow(co,-1,ph2))%(q-1) if ph2>1 else 0
        assert all((q-1)%a==0 for a in h)
        ds=[(q-1)//a for a in h]
        if safe(q,ds):skipped+=1;continue
        tests+=1
        targets={}
        for t,zs in enumerate(tr):
            lab=[]
            for i,z in enumerate(zs):
                w=z if mode=="plain" else sts[i][2][1][z]
                ratio=prod(pow(p,a,q) for p,a in zip(S[i],w))%q
                if E is not None:ratio=pow(ratio,E,q)
                lab.append(pow((N+i-1)*ratio,h[i],q))
            targets.setdefault(tuple(lab),[]).append(t)
        keep=set()
        for m in range(2,q-1):
            key=tuple(pow(m+i-1,h[i],q) for i in range(3))
            if key in targets:
                keep.update(targets.pop(key))
                if not targets:break
        old=len(tr);tr=[z for t,z in enumerate(tr) if t in keep]
        if len(tr)!=old:stats.append((q,old,len(tr),ds))
        if not tr:break
    print("RELATIVE",L,mode,"remain",len(tr),"tests",tests,"safe skips",skipped,"reductions",stats,flush=True)
    return tr

def short_certificate(p2):
    # All prime support factors were certified by hard.verify_supports().
    p,q=S[1]
    assert (pow(p,1,5),pow(q,1,5))==(2,3)
    assert (pow(p,2,11),pow(q,2,11))==(3,4)
    assert (pow(p,11,23),pow(q,11,23))==(1,22)
    assert (pow(p,25,101),pow(q,25,101))==(10,91)
    assert pow(10,4,101)==1 and 10*91%101==1
    assert (pow(p,20,101),pow(q,20,101))==(95,84)
    assert pow(95,5,101)==1 and 95*84%101==1
    assert pow(N,5,101)==1
    masks=hard.masks_for(1)
    w=(0,0,0,0,0,0,1,1,1,1)
    assert set(masks[0])=={(0,)*10,w}
    assert masks[1]==[(0,0)]
    left=(N-1)*prod(pow(a,e,101) for a,e in zip(S[0],w))%101
    assert left==16 and pow(left,50,101)==1
    residues=[m for m in range(1,101) if pow(m,5,101)==1]
    labels=[(m,pow(m-1,50,101)) for m in residues]
    assert labels==[(1,0),(36,100),(84,100),(87,100),(95,100)]
    assert all(b!=1 for _,b in labels)
    assert all(t[0]==w and t[1]==(0,0) for t in p2)
    print("short independent certificate: left mask",w,"center residues/left labels",labels,flush=True)

def main():
    audit_affine()
    hard.verify_supports()
    p2=hard.run(1,None);assert len(p2)==7
    p4=hard.run(2,p2);assert len(p4)==273
    # Compare complete ambient survivors to progressively stronger tests,
    # using identical external-prime ranges.
    for L,p in ((2,p2),(4,p4)):
        plain=scan(L,p,"plain",10000)
        constrained=scan(L,p,"primary2",10000)
        multi=scan(L,p,"primary2+5",1000)
        assert set(constrained)<=set(plain)
        assert len(plain)==(7 if L==2 else 104)
        assert len(constrained)==(7 if L==2 else 25)
        assert not multi
    short_certificate(p2)
    print("PASS")
if __name__=="__main__":
    main()
