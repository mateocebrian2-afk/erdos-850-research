"""Joint external-prime images of the SAME support exponent vector.

All image-membership tests use exact modular diagonalization. A cap is
a skip, not an exclusion. The implementation uses the 2-primary component."""
import sys,importlib.util
from pathlib import Path
from itertools import product
from math import gcd,prod
import random,time

root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("rel274",root/"relative_primary_subgroups"/"check.py")
rel=importlib.util.module_from_spec(spec);spec.loader.exec_module(rel)
lift=rel.lift

def diagonal_rows(A,H,n):
    """U A V=D mod 2^H, all pivots powers of 2; retain left transform U."""
    m=2**H;k=len(A)
    B=[list(row) for row in A];U=lift.eye(k);V=lift.eye(n);piv=[]
    for t in range(min(k,n)):
        v,i,j=min((lift.val(B[a][b],2,H),a,b) for a in range(t,k) for b in range(t,n))
        if v==H:break
        B[i],B[t]=B[t],B[i];U[i],U[t]=U[t],U[i]
        for mat in (B,V):
            for row in mat:row[j],row[t]=row[t],row[j]
        p=2**v;z=pow(B[t][t]//p,-1,m)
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
    assert lift.matmul(lift.matmul(U,A,m),V,m)==B
    assert all(B[i][j]==(2**piv[i] if i==j and i<len(piv) else 0)
               for i in range(k) for j in range(n))
    return piv,U

def image_conditions(rows,hs,offsets):
    """Membership for the vector of external labels, not just each label."""
    H=max(hs);m=2**H
    scale=[2**(H-h) for h in hs]
    A=[[a*s%m for a in row] for row,s in zip(rows,scale)]
    piv,U=diagonal_rows(A,H,len(A[0]))
    out=[]
    for j,u in enumerate(U):
        mod=2**piv[j] if j<len(piv) else m
        if mod==1:continue
        c=tuple(a*s%mod for a,s in zip(u,scale))
        rhs=sum(a*b for a,b in zip(c,offsets))%mod
        if any(c):out.append((c,rhs,mod))
        else:assert rhs==0
    return out

def member(conds,t):
    return all((sum(a*b for a,b in zip(row,t))-rhs)%m==0 for row,rhs,m in conds)

def audit_images():
    rng=random.Random(274);n=0
    for H in (1,2,3):
        m=2**H
        for _ in range(35):
            nr,nc=rng.randrange(1,4),rng.randrange(1,4)
            hs=[rng.randrange(1,H+1) for i in range(nr)]
            rows=[[rng.randrange(2**h) for i in range(nc)] for h in hs]
            offs=[rng.randrange(2**h) for h in hs]
            C=image_conditions(rows,hs,offs)
            actual={tuple((sum(a*b for a,b in zip(row,z))+off)%2**h
                          for row,off,h in zip(rows,offs,hs))
                    for z in product(range(m),repeat=nc)}
            all_labels=product(*(range(2**h) for h in hs))
            got={t for t in all_labels if member(C,t)}
            assert got==actual
            n+=1
    print("joint image brute audits",n)
    # Strict example: each row image is full, but the joint label (0,1)
    # is not in the diagonal line image.
    C=image_conditions([[1],[1]],[1,1],[0,0])
    assert member(C,(0,0)) and member(C,(1,1))
    assert not member(C,(0,1)) and not member(C,(1,0))

def prepare(N,S,limit):
    us=set.union(*S);ps=[sorted(s) for s in S]
    structs=[rel.structure(p,us,2,1)[0] for p in ps]
    lists=[list(s[1]) for s in structs]
    if prod(map(len,lists))>5000:return None
    masks=[z for z in product(*lists) if sum(any(x%2 for x in v) for v in z)>=2]
    data=[]
    for q in lift.prime_list(limit+1):
        if q<5 or q in us:continue
        h,ph,co,g,digits=lift.sylow(q,2)
        tbl={pow(g,d,q):d for d in range(ph)}
        # A log table for all nonzero residues, used for the actual
        # common-center residue and all three position labels.
        log=[None]+[tbl[pow(a,co,q)] for a in range(1,q)]
        dls=[[log[p%q] for p in pos] for pos in ps]
        rows=[[sum(a*b for a,b in zip(dl,z))%ph for z in st[2]]
              for dl,st in zip(dls,structs)]
        steps=[gcd(ph,*row) for row in rows]
        const=[log[(N+i-1)%q] for i in range(3)]
        sigs=sorted({tuple((log[m+i-1]-const[i])%ph for i in range(3))
                     for m in range(2,q-1)})
        data.append({"q":q,"h":h,"ph":ph,"logs":dls,"rows":rows,"steps":steps,"sigs":sigs})
    return masks,structs,data

def mask_options(mask,structs,data):
    reps=[st[1][z] for st,z in zip(structs,mask)]
    out=[]
    for e in data:
        offs=[sum(a*b for a,b in zip(row,z))%e["ph"] for row,z in zip(e["logs"],reps)]
        opts=[t for t in e["sigs"] if all((t[i]-offs[i])%e["steps"][i]==0 for i in range(3))]
        out.append({**e,"offs":offs,"opts":opts})
    return out

def constraints(es):
    return [image_conditions([e["rows"][i] for e in es],[e["h"] for e in es],
                             [e["offs"][i] for e in es]) for i in range(3)]

def extend(states,es,e,cap):
    C=constraints(es+[e])
    vals=[sorted({t[i] for t in e["opts"]}) for i in range(3)]
    nxt=[]
    for st in states:
        allowed=[]
        for i,c in enumerate(C):
            prefix=[t[i] for t in st]
            checks=[(row[-1],(rhs-sum(a*b for a,b in zip(row[:-1],prefix)))%m,m)
                    for row,rhs,m in c]
            v={x for x in vals[i] if all((a*x-b)%m==0 for a,b,m in checks)}
            if not v:break
            allowed.append(v)
        if len(allowed)<3:continue
        for t in e["opts"]:
            if all(t[i] in allowed[i] for i in range(3)):
                nxt.append(st+(t,))
                if len(nxt)>cap:return None
    return nxt

def run_fixed(es,cap=20000):
    states=[()];prefix=[]
    for e in es:
        states=extend(states,prefix,e,cap)
        if states is None:return None
        if not states:return []
        prefix.append(e)
    return states

def reduce_witness(es,cap=20000):
    es=list(es);i=0
    while i<len(es):
        trial=es[:i]+es[i+1:]
        if trial and run_fixed(trial,cap)==[]:es=trial
        else:i+=1
    assert run_fixed(es,cap)==[]
    return es

def walk(opts,cap=10000,max_primes=25):
    for e in opts:
        if not e["opts"]:return "individual",[e],[(e["q"],0,0)],0
    # h=1 adds nothing once parity mask is fixed, after options nonempty.
    selected=sorted((e for e in opts if e["h"]>1),
                    key=lambda e:(len(e["opts"]),-e["h"],e["q"]))
    states=[()];es=[];stats=[];skips=0
    for e in selected:
        ns=extend(states,es,e,cap)
        if ns is None:
            skips+=1;continue
        states=ns;es.append(e);stats.append((e["q"],len(e["opts"]),len(states)))
        if not states:return "joint",es,stats,skips
        if len(es)>=max_primes:break
    return "open",es,stats,skips

def run_support(N,S,limit,detail=False,max_masks=5000,reduce_first=False):
    prepared=prepare(N,S,limit)
    if prepared is None:return {"N":N,"status":"mask cap"}
    masks,structs,data=prepared
    co={"individual":0,"joint":0,"open":0};first=None
    for mask in masks[:max_masks]:
        opts=mask_options(mask,structs,data)
        typ,es,stats,skip=walk(opts)
        co[typ]+=1
        if typ=="joint" and first is None:
            short=reduce_witness(es) if reduce_first else es
            first={"mask":mask,"q":[e["q"] for e in short],
                   "local_counts":[len(e["opts"]) for e in short],
                   "original_steps":stats,"skipped":skip}
            if detail:
                partial=[()];pre=[];counts=[]
                for e in short:
                    partial=extend(partial,pre,e,20000)
                    assert partial is not None
                    counts.append(len(partial));pre.append(e)
                assert not partial
                first["short_counts"]=counts
        if detail:print("mask result",N,mask,typ,stats[-1:] if stats else [],flush=True)
    missing=len(masks)-min(len(masks),max_masks)
    result={"N":N,"n_masks":len(masks),**co,"unattempted":missing,"first_joint":first,
            "status":"closed" if not missing and not co["open"] else "open"}
    return result

def main():
    audit_images()
    hard=rel.hard
    hard.verify_supports()
    N=hard.N;S=[set(s) for s in hard.S]
    print("HARD joint 2-primary",run_support(N,S,1000,detail=True,reduce_first=True),flush=True)
    s=lift.spf(10000)
    for n in (415,799,6769):
        S=[lift.support(v,s) for v in (n-1,n,n+1)]
        print("small diagnostic",run_support(n,S,500,reduce_first=True),flush=True)
    # An individual high support previously required cubic local masks.
    n=10000000000000000297649
    S=lift.high_support(n)
    if S is not None:
        print("high diagnostic",run_support(n,S,500,max_masks=1000,reduce_first=False),flush=True)
    print("PASS")
if __name__=="__main__":
    main()
