"""Exact parent-fiber lifting of the hard support, degree 2 -> 4 -> 8."""
import sys
import importlib.util
from pathlib import Path
from itertools import product
from functools import lru_cache
import random

root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("lift270",root/"joint_primary_mask_lifting"/"check.py")
lift=importlib.util.module_from_spec(spec);spec.loader.exec_module(lift)
from check import prove_prime

N=7014144371276872831
S=[(2,3,5,7,11,13,17,19,204751,3531757),
   (14207,493710450572033),
   (2,23,29,31,37,41,43,47,463,1867)]
FACTOR_EXP=[(1,)*10,(1,1),(7,)+(1,)*9]
ELL=2
MASK_CAP=100000
PAIR_CAP=200000
PRIMES=lift.prime_list(2000)
LIMIT=4096

def verify_supports():
    for i,ps in enumerate(S):
        assert all(prove_prime(p) for p in ps)
        n=N+i-1
        for p,e in zip(ps,FACTOR_EXP[i]):
            assert n%p**e==0
            n//=p**e
            assert n%p!=0
        assert n==1

def masks_for(k):
    L=ELL**k;union=set(p for s in S for p in s)
    out=[]
    for ps in S:
        qs=[q for q in sorted(union-set(ps)) if q>2 and (q-1)%ELL==0]
        logs=[([lift.logdigit(p,q,ELL) for p in ps],lift.sylow(q,ELL)[0]) for q in qs]
        H=max([k]+[h for _,h in logs])
        rows=[[x*ELL**(H-h)%ELL**H for x in d] for d,h in logs]
        masks=lift.project(rows,ELL,H,len(ps),k,cap=MASK_CAP)
        assert masks is not None,("mask cap",k,ps)
        assert len(set(masks))==len(masks)
        out.append(masks)
    return out

@lru_cache(maxsize=400)
def buckets(q,s,i,L):
    """Bitsets keyed by exact truncated valuation and unit coset label."""
    Q=q**s
    tables=[lift.cosets(q,s-t,L) for t in range(s)]
    out={}
    for m,(t,u) in enumerate(lift.residues(q,s,i)):
        if t==s:continue
        key=t,tables[t][u]
        out[key]=out.get(key,0)|(1<<m)
    return out

def fast_maps(N,i,ps,masks,ids,q,s,L):
    Q=q**s;v=lift.val(N+i,q);a=(N+i)//q**v;own=q in ps
    assert own==(v>0)
    qindex=ps.index(q) if own else None
    tabs=[lift.cosets(q,s-t,L) for t in range(s)]
    mods=[q**(s-t) for t in range(s)]
    power=[[[pow(p,e,mod) for e in range(L)] for p in ps] for mod in mods]
    table=buckets(q,s,i,L);zero=(1<<((-i)%Q)) if own else 0
    out={}
    for id in ids:
        z=masks[id]
        ts=[t for t in range(1,s) if t%L==(v+z[qindex])%L] if own else [0]
        bits=zero
        for t in ts:
            mod=mods[t];w=a%mod
            for j,e in enumerate(z):
                if j!=qindex:w=w*power[t][j][e]%mod
            bits|=table.get((t,tabs[t][w]),0)
        out[id]=bits
    return out

def make_fibers(masks,L,parents):
    if parents is None:
        ids=[list(range(len(m))) for m in masks]
        size=len(ids[1]);allc=(1<<len(ids[2]))-1
        nz=sum(1<<j for j,z in enumerate(masks[2]) if any(x%ELL for x in z))
        records={}
        for a,z in enumerate(masks[0]):
            for b,w in enumerate(masks[1]):
                n=int(any(x%ELL for x in z))+int(any(x%ELL for x in w))
                poss=allc if n==2 else nz if n==1 else 0
                if poss:records[a*size+b]=poss
        return [(ids,records)]
    old=L//ELL
    groups=[]
    for ms in masks:
        group={}
        for j,z in enumerate(ms):group.setdefault(tuple(x%old for x in z),[]).append(j)
        groups.append(group)
    fibers=[];nrecords=0
    for p in parents:
        ids=[g.get(z,[]) for g,z in zip(groups,p)]
        if not all(ids):continue
        size=len(ids[1]);pairs=len(ids[0])*size
        nrecords+=pairs
        if nrecords>PAIR_CAP:raise RuntimeError("parent fiber pair cap")
        allc=(1<<len(ids[2]))-1
        records={j:allc for j in range(pairs)}
        fibers.append((ids,records))
    return fibers

def count(fibers):
    return len(fibers),sum(len(rec) for ids,rec in fibers),sum(v.bit_count() for ids,rec in fibers for v in rec.values())

def filter_fibers(fibers,maps):
    out=[]
    for ids,records in fibers:
        aa,bb,cc=ids;size=len(bb)
        cache={};kept={}
        for ab,old in records.items():
            a,b=divmod(ab,size)
            inter=maps[0][aa[a]]&maps[1][bb[b]]
            if not inter:continue
            if inter not in cache:
                cache[inter]=sum(1<<j for j,c in enumerate(cc) if maps[2][c]&inter)
            remain=old&cache[inter]
            if remain:kept[ab]=remain
        if kept:out.append((ids,kept))
    return out

def materialize(fibers,masks,cap=100000):
    if count(fibers)[2]>cap:raise RuntimeError("materialization cap")
    out=[]
    for ids,records in fibers:
        aa,bb,cc=ids;size=len(bb)
        for ab,v in records.items():
            a,b=divmod(ab,size)
            while v:
                j=(v&-v).bit_length()-1;v&=v-1
                out.append((masks[0][aa[a]],masks[1][bb[b]],masks[2][cc[j]]))
    assert len(set(out))==len(out)
    return out

def moduli(L):
    union={p for s in S for p in s}
    mods=[]
    for q in PRIMES:
        s=1
        while q**(s+1)<=LIMIT:s+=1
        if q in union:
            if s==1:continue
        elif (q-1)*q**(s-1)%(L if L==8 else 2):continue
        mods.append((q,s))
    # At degree 8, strong own-prime tests first, then external q with
    # a genuinely eighth-order unit character. Skipping moduli is safe.
    return sorted(mods,key=(lambda qs:(qs[0] not in union,qs[0])) if L==8 else (lambda qs:qs[0]**qs[1]))

def labels409(triple):
    out=[];units=[]
    for i,(ps,z) in enumerate(zip(S,triple)):
        u=(N+i-1)%409
        for p,e in zip(ps,z):u=u*pow(p,e,409)%409
        units.append(u);out.append(pow(u,51,409))
    return units,out

def run(k,parents):
    L=ELL**k;masks=masks_for(k)
    fibers=make_fibers(masks,L,parents)
    stats=[count(fibers)]
    print("DEGREE",L,"mask counts",list(map(len,masks)),"initial",stats[0],flush=True)
    for q,s in moduli(L):
        if not fibers:break
        if L==8 and q==409:
            last=materialize(fibers,masks)
            print("last masks",[(z,labels409(z)) for z in last],flush=True)
            assert len(last)==2
            assert all(labels409(z)[1]==[378,378,266] for z in last)
        active=[set(id for ids,rec in fibers for id in ids[i]) for i in range(3)]
        maps=[fast_maps(N,i-1,S[i],masks[i],active[i],q,s,L) for i in range(3)]
        fibers=filter_fibers(fibers,maps)
        state=count(fibers)
        if state!=stats[-1]:
            stats.append(state)
            print("reduce",L,q,s,state,flush=True)
    out=materialize(fibers,masks)
    print("DEGREE",L,"remaining",len(out),flush=True)
    return out

def audit_fast():
    rng=random.Random(850);n=0
    for L in (2,4,8):
        for i,ps in enumerate(S):
            for q,s in ((2,8),(3,4),(5,3),(7,2),(13,1),(41,1),(409,1)):
                zs=[tuple(rng.randrange(L) for p in ps) for _ in range(8)]
                got=fast_maps(N,i-1,ps,zs,range(len(zs)),q,s,L)
                for j,z in enumerate(zs):
                    assert got[j]==lift.mask_bits(N,i-1,list(ps),z,q,s,L)
                    n+=1
    print("fast valuation/unit bucket audits",n)

def audit_fibers():
    rng=random.Random(403);n=0
    for _ in range(150):
        # Synthetic independent finite mask fibers with three positions.
        ids=[list(range(rng.randrange(1,7))) for i in range(3)]
        size=len(ids[1]);fibers=[(ids,{a*size+b:(1<<len(ids[2]))-1
                                     for a in ids[0] for b in ids[1]})]
        want=set(product(*ids));masks=[[(a,) for a in ii] for ii in ids]
        for j in range(3):
            maps=[{a:rng.randrange(64) for a in ii} for ii in ids]
            fibers=filter_fibers(fibers,maps)
            want={z for z in want if maps[0][z[0]]&maps[1][z[1]]&maps[2][z[2]]}
            got={tuple(t[0] for t in z) for z in materialize(fibers,masks)}
            assert got==want
            n+=1
    print("parent fiber bitset join audits",n)

def main():
    verify_supports()
    audit_fast();audit_fibers()
    p=run(1,None);assert len(p)==7
    p=run(2,p);assert len(p)==273
    p=run(3,p);assert not p
    allowed=[(m,pow((m+1)%409,51,409)) for m in range(409)
             if pow((m-1)%409,51,409)==378 and pow(m,51,409)==378]
    assert allowed==[(188,378),(189,66),(331,408)]
    assert all(c!=266 for m,c in allowed)
    print("409 final coset certificate",allowed)
    print("ALL FIBERS CLOSED -- FIXED SUPPORT CERTIFICATE",N)

if __name__=="__main__":
    main()
