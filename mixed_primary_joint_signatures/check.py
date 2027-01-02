"""Mixed-primary joint signatures: same residue at each q, same exponent
vector across every q. Exact finite image tests; cap means skip, not reject."""
from pathlib import Path
import importlib.util
from itertools import product
from math import gcd,lcm,prod
import random

root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("rel",root/"relative_primary_subgroups"/"check.py")
rel=importlib.util.module_from_spec(spec);spec.loader.exec_module(rel)
lift=rel.lift

def diagonal_rows(A,H,n,r):
    """U A V=D mod r^H, all pivots powers of r; retain left transform U."""
    m=r**H;k=len(A)
    B=[list(row) for row in A];U=lift.eye(k);V=lift.eye(n);piv=[]
    for t in range(min(k,n)):
        v,i,j=min((lift.val(B[a][b],r,H),a,b) for a in range(t,k) for b in range(t,n))
        if v==H:break
        B[i],B[t]=B[t],B[i];U[i],U[t]=U[t],U[i]
        for mat in (B,V):
            for row in mat:row[j],row[t]=row[t],row[j]
        p=r**v;z=pow(B[t][t]//p,-1,m)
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
    assert all(B[i][j]==(r**piv[i] if i==j and i<len(piv) else 0)
               for i in range(k) for j in range(n))
    return piv,U

def image_conditions(rows,hs,offsets,r):
    """Membership for the vector of external labels, not just each label."""
    H=max(hs);m=r**H
    scale=[r**(H-h) for h in hs]
    A=[[a*s%m for a in row] for row,s in zip(rows,scale)]
    piv,U=diagonal_rows(A,H,len(A[0]),r)
    out=[]
    for j,u in enumerate(U):
        mod=r**piv[j] if j<len(piv) else m
        if mod==1:continue
        c=tuple(a*s%mod for a,s in zip(u,scale))
        rhs=sum(a*b for a,b in zip(c,offsets))%mod
        if any(c):out.append((c,rhs,mod))
        else:assert rhs==0
    return out

def member(conds,t):
    return all((sum(a*b for a,b in zip(row,t))-rhs)%m==0 for row,rhs,m in conds)



def audit():
    rng=random.Random(276);count=0
    for r,H in ((2,3),(3,2),(5,2),(7,1)):
        for _ in range(35):
            nr,nc=rng.randrange(1,4),rng.randrange(1,3)
            hs=[rng.randrange(1,H+1) for i in range(nr)]
            rows=[[rng.randrange(r**h) for i in range(nc)] for h in hs]
            offs=[rng.randrange(r**h) for h in hs]
            C=image_conditions(rows,hs,offs,r)
            im={tuple((sum(a*b for a,b in zip(row,z))+off)%r**h
                      for row,off,h in zip(rows,offs,hs))
                for z in product(range(r**H),repeat=nc)}
            got={t for t in product(*(range(r**h) for h in hs)) if member(C,t)}
            assert got==im
            count+=1
    # Mixed CRT and common option constraint: both primary projections
    # are separately feasible; both local options are individually
    # feasible; no common solution exists after intersecting.
    # qA labels {(0,0),(1,1)}, qB labels {(0,1),(1,0)}.
    # Both rows are [1] mod 2 or 3 (same exponent).
    a=[(0,0),(1,1)];b=[(0,1),(1,0)]
    assert {t[0] for t in a}=={t[0] for t in b}
    assert {t[1] for t in a}=={t[1] for t in b}
    assert not set(a)&set(b)
    assert all(any(z%2==x and z%3==y for z in range(6)) for x,y in a+b)
    # Exhaustive CRT check using random local option tables.
    for _ in range(70):
        A=[[rng.randrange(2) for _ in range(2)] for i in range(2)]
        B=[[rng.randrange(3) for _ in range(2)] for i in range(2)]
        ca=image_conditions(A,[1,1],[0,0],2);cb=image_conditions(B,[1,1],[0,0],3)
        opts=[{t for t in product(range(2),range(3)) if rng.randrange(2)} for i in range(2)]
        brute={(tuple((sum(a*z for a,z in zip(A[i],v))%2,
                       sum(b*z for b,z in zip(B[i],v))%3) for i in range(2)))
               for v in product(range(6),repeat=2)}
        brute={v for v in brute if all(t in o for t,o in zip(v,opts))}
        got={t for t in product(*opts) if member(ca,[v[0] for v in t]) and member(cb,[v[1] for v in t])}
        assert got==brute
    print("primary image audits",count,"mixed CRT common-option audits",70,flush=True)

def prepare(N,S,rs,limit,mask_cap=5000):
    us=set.union(*S);ps=[sorted(s) for s in S]
    st={(r,i):rel.structure(p,us,r,int(r==2))[0] for r in rs for i,p in enumerate(ps)}
    lists=[list(st[2,i][1]) for i in range(3)]
    if prod(map(len,lists))>mask_cap:return None
    masks=[z for z in product(*lists) if sum(any(x%2 for x in v) for v in z)>=2]
    spf=lift.spf(limit+1);data=[]
    keys=[(r,i) for r in rs for i in range(3)]
    if not masks:return masks,st,keys,data
    for q in lift.prime_list(limit+1):
        if q<5 or q in us:continue
        f=rel.factor(q-1,spf)
        raws=[lcm(*(rel.order(p%q,q,f) for p in pos)) for pos in ps]
        components={}
        for r in rs:
            if (q-1)%r:continue
            h,ph,co,g,_=lift.sylow(q,r)
            tbl={pow(g,d,q):d for d in range(ph)}
            log=[None]+[tbl[pow(a,co,q)] for a in range(1,q)]
            for i,pos in enumerate(ps):
                d=[log[p%q] for p in pos]
                row=[sum(a*b for a,b in zip(d,z))%ph for z in st[r,i][2]]
                components[r,i]=(h,ph,log,d,row,gcd(ph,*row),log[(N+i-1)%q])
        # Every omitted primary factor must still lie in the raw support group.
        powers=[[((q-1)//ph)*gcd(raws[i],ph) for r,ph in f if r not in rs] for i in range(3)]
        inv=[pow((N+i-1)%q,-1,q) for i in range(3)]
        ms=[m for m in range(2,q-1) if all(pow((m+i-1)*inv[i]%q,e,q)==1
                                              for i in range(3) for e in powers[i])]
        sigs=sorted({tuple((components[key][2][m+key[1]-1]-components[key][6])%components[key][1]
                           if key in components else 0 for key in keys) for m in ms})
        data.append({"q":q,"components":components,"sigs":sigs})
    return masks,st,keys,data

def mask_options(mask,st,keys,data):
    reps={k:st[k][1][mask[k[1]] if k[0]==2 else (0,)*len(mask[k[1]])] for k in keys}
    out=[]
    for e in data:
        off={k:sum(a*b for a,b in zip(c[3],reps[k]))%c[1] for k,c in e["components"].items()}
        opts=[t for t in e["sigs"] if all((t[j]-off[k])%e["components"][k][5]==0
                                                  for j,k in enumerate(keys) if k in off)]
        out.append({**e,"off":off,"opts":opts})
    return out

def constraints(es,keys):
    C=[]
    for j,k in enumerate(keys):
        active=[a for a,e in enumerate(es) if k in e["components"]]
        if not active:continue
        cs=[es[a]["components"][k] for a in active]
        cond=image_conditions([c[4] for c in cs],[c[0] for c in cs],
                              [es[a]["off"][k] for a in active],k[0])
        for row,rhs,m in cond:
            padded=[0]*len(es)
            for a,x in zip(active,row):padded[a]=x
            C.append((j,padded,rhs,m))
    return C

def compatible(t,C):
    return all((sum(x*y[j] for x,y in zip(row,t))-rhs)%m==0 for j,row,rhs,m in C)

def pair_reduce(es,keys):
    # Arc consistency is sound: remove a tuple only if no tuple at
    # another prime can extend it to a joint image. Not sufficient alone.
    es=[{**e,"opts":list(e["opts"])} for e in es]
    pairs={(i,j):constraints([es[i],es[j]],keys) for i in range(len(es)) for j in range(i+1,len(es))}
    changed=True;removed=0
    while changed:
        changed=False
        for (i,j),C in pairs.items():
            if not C:continue
            a,b=es[i]["opts"],es[j]["opts"]
            aa=[x for x in a if any(compatible((x,y),C) for y in b)]
            bb=[y for y in b if any(compatible((x,y),C) for x in aa)]
            if len(aa)<len(a) or len(bb)<len(b):
                changed=True;removed+=len(a)+len(b)-len(aa)-len(bb)
                es[i]["opts"],es[j]["opts"]=aa,bb
                if not aa or not bb:return es,removed
    return es,removed

def extend(states,es,e,keys,cap):
    C=constraints(es+[e],keys)
    by={}
    for j,row,rhs,m in C:by.setdefault(j,[]).append((row,rhs,m))
    vals={j:sorted({t[j] for t in e["opts"]}) for j in by}
    nxt=[]
    for st in states:
        allowed={}
        for j,conds in by.items():
            checks=[(row[-1],(rhs-sum(a*t[j] for a,t in zip(row[:-1],st)))%m,m)
                    for row,rhs,m in conds]
            v={x for x in vals[j] if all((a*x-b)%m==0 for a,b,m in checks)}
            if not v:break
            allowed[j]=v
        if len(allowed)<len(by):continue
        for t in e["opts"]:
            if all(t[j] in v for j,v in allowed.items()):
                nxt.append(st+(t,))
                if len(nxt)>cap:return None
    return nxt

def walk(opts,keys,cap=6000,max_primes=20):
    for e in opts:
        if not e["opts"]:return "individual",[e["q"]],0
    # Include fixed-label primes; they can constrain later options.
    cand=sorted((e for e in opts if any(c[5]<c[1] for c in e["components"].values())),
                key=lambda e:(len(e["opts"]),-len(e["components"]),e["q"]))
    # Keep only useful rows. Every local option table has finite size.
    # The first 24 small tables support cheap pair propagation.
    selected=cand[:24]
    reduced,removed=pair_reduce(selected,keys)
    if any(not e["opts"] for e in reduced):
        return "arc",[e["q"] for e in selected],removed
    reduced_by={e["q"]:e for e in reduced}
    cand=[reduced_by.get(e["q"],e) for e in cand]
    cand.sort(key=lambda e:(len(e["opts"]),-len(e["components"]),e["q"]))
    states=[()];es=[]
    for e in cand:
        ns=extend(states,es,e,keys,cap)
        if ns is None:continue
        states=ns;es.append(e)
        if not states:return "joint",[f["q"] for f in es],removed
        if len(es)>=max_primes:break
    return "open",[f["q"] for f in es],removed

def reduce_arc(es,keys):
    es=list(es);i=0
    assert any(not e["opts"] for e in pair_reduce(es,keys)[0])
    while i<len(es):
        trial=es[:i]+es[i+1:]
        if trial and any(not e["opts"] for e in pair_reduce(trial,keys)[0]):es=trial
        else:i+=1
    end,removed=pair_reduce(es,keys)
    assert any(not e["opts"] for e in end)
    return {"q":[e["q"] for e in es],"before":[len(e["opts"]) for e in es],
            "after":[len(e["opts"]) for e in end],"removed":removed}

def run_support(N,S,rs,limit):
    prep=prepare(N,S,rs,limit)
    if prep is None:return {"N":N,"r":rs,"status":"mask cap"}
    masks,st,keys,data=prep
    co={k:0 for k in ("individual","arc","joint","open")};first=None;individual_primes=[]
    for mask in masks:
        opts=mask_options(mask,st,keys,data)
        typ,qs,removed=walk(opts,keys)
        co[typ]+=1
        if typ=="individual":individual_primes.extend(qs)
        if typ=="arc":
            es=[next(e for e in opts if e["q"]==q) for q in qs]
            print("minimal arc certificate",N,rs,mask,reduce_arc(es,keys),flush=True)
        if typ in ("arc","joint") and first is None:
            first={"mask":mask,"kind":typ,"q":qs,"arc_removed":removed}
    return {"N":N,"r":rs,"masks":len(masks),**co,"individual_primes":individual_primes,"first_joint":first}



def fixed(es,keys,cap=30000):
    states=[()];prefix=[]
    for e in es:
        states=extend(states,prefix,e,keys,cap)
        if states is None:return None
        if not states:return []
        prefix.append(e)
    return states

def projected(es,keys,r):
    js=[j for j,k in enumerate(keys) if k[0]==r]
    ks=[keys[j] for j in js]
    out=[]
    for e in es:
        out.append({**e,"opts":sorted({tuple(t[j] for j in js) for t in e["opts"]})})
    return out,ks

def find_strict(limit=12000):
    # Find genuine arithmetic examples of joint rejection, with both
    # primary projections of the SAME local option tables feasible.
    spf=lift.spf(limit+2);tried=survived=0
    for N in range(100,limit+1):
        S=[lift.support(v,spf) for v in (N-1,N,N+1)]
        prep=prepare(N,S,(2,3),200)
        if prep is None:continue
        masks,st,keys,data=prep
        if not masks:continue
        tried+=1
        for mask in masks:
            opts=mask_options(mask,st,keys,data)
            if any(not e["opts"] for e in opts):continue
            survived+=1
            typ,qs,removed=walk(opts,keys,max_primes=25)
            if typ not in ("arc","joint"):continue
            es=[next(e for e in opts if e["q"]==q) for q in qs]
            if fixed(es,keys)!=[]:continue
            i=0
            while i<len(es):
                sub=es[:i]+es[i+1:]
                if sub and fixed(sub,keys)==[]:es=sub
                else:i+=1
            witnesses=[]
            for r in (2,3):
                ep,kp=projected(es,keys,r)
                sol=fixed(ep,kp)
                if not sol:break
                witnesses.append(sol[0])
            if len(witnesses)==2:
                detail={"N":N,"S":[sorted(s) for s in S],"mask":mask,
                        "q":[e["q"] for e in es],"opts":[e["opts"] for e in es],
                        "separate_witnesses":witnesses}
                print("STRICT ARITHMETIC MIXED WITNESS",detail,flush=True)
                return detail
        if tried>=300:break
    print("strict search: structural centers tested",tried,"local survivors",survived,"no strict witness found",flush=True)
    return None


def audit_strict1725():
    """Independent enumeration in multiplicative residues, no log/Smith code."""
    N=1725;S=((2,431),(3,5,23),(2,863));qset=(127,109,67,73)
    mask=((0,0),(1,1,1),(1,1));U=set(p for pos in S for p in pos)
    assert all(prod(p**e for p,e in zip(pos,ex))==N+i-1
               for i,(pos,ex) in enumerate(zip(S,((2,1),(1,2,1),(1,1)))))
    def part(q,r):
        ph=1
        while (q-1)%(ph*r)==0:ph*=r
        return (q-1)//ph
    def proj(p,q,r):return pow(p,part(q,r),q)
    ks=[(r,i) for r in (2,3) for i in range(3)]
    imgs={}
    for r,i in ks:
        mod=8 if r==2 else 27
        # The maximum primary depth (support and external) is exactly bounded.
        for q in set(qset)|(U-set(S[i])):
            assert mod%((q-1)//part(q,r))==0
        allowed=set()
        for z in product(range(mod),repeat=len(S[i])):
            if r==2 and tuple(x%2 for x in z)!=mask[i]:continue
            if any(prod(pow(proj(p,q,r),a,q) for p,a in zip(S[i],z))%q!=1
                   for q in U-set(S[i]) if q>2):continue
            allowed.add(tuple(prod(pow(proj(p,q,r),a,q) for p,a in zip(S[i],z))%q
                              for q in qset))
        imgs[r,i]=allowed
    # Compute full subgroup directly by repeated multiplication (no orders/logs).
    def subgroup(ps,q):
        H={1};queue=[1]
        for x in queue:
            for p in ps:
                a=x*p%q
                if a not in H:H.add(a);queue.append(a)
        return H
    opts=[]
    for j,q in enumerate(qset):
        raw=[subgroup(pos,q) for pos in S]
        # Omitted prime factor components: 7 at 127, 11 at 67;
        # 109 and 73 have no omitted factors.
        omitted=7 if q==127 else 11 if q==67 else 1
        e=(q-1)//omitted
        raw_proj=[{pow(a,e,q) for a in H} for H in raw]
        tab=set()
        for m in range(2,q-1):
            t=[(m+i-1)*pow(N+i-1,-1,q)%q for i in range(3)]
            if any(pow(t[i],e,q) not in raw_proj[i] for i in range(3)):continue
            sig=tuple(proj(t[i],q,r) for r,i in ks)
            if all(sig[k] in {v[j] for v in imgs[key]} for k,key in enumerate(ks)):
                tab.add(sig)
        opts.append(sorted(tab))
    assert list(map(len,opts))==[6,7,8,10]
    hits=[0,0,0]
    for v in product(*opts):
        p=[all(tuple(t[k] for t in v) in imgs[key] for k,key in enumerate(ks) if key[0]==r)
           for r in (2,3)]
        hits[0]+=p[0];hits[1]+=p[1];hits[2]+=all(p)
    assert hits[0]>0 and hits[1]>0 and hits[2]==0
    print("INDEPENDENT RANK-SIX 1725", "local counts",list(map(len,opts)),
          "image sizes",[len(imgs[k]) for k in ks],"primary and joint hits",hits,flush=True)

def audit_cutoffs():
    # The character bound from PR273 applies with d=gcd(L,q-1), for
    # any integer L. It is uniform in the three prescribed labels.
    for d,Q in ((6,84386),(10,2567202),(15,34247702),(30,2540368802),(210,336561113095202)):
        E=2*(d-1)*(d*d-d-1);K=4*d*d-1
        assert Q>K and (Q-K)**2>E*E*Q
        assert Q-1>K and (Q-1-K)**2<=E*E*(Q-1)
        assert 2*(Q-K)>E*E
    print("mixed truncated character cutoffs: five exact audits",flush=True)

def main():
    audit()
    audit_cutoffs()
    audit_strict1725()
    hard=rel.hard;hard.verify_supports()
    s=lift.spf(10000)
    for n in (415,6769,799):
        S=[lift.support(v,s) for v in (n-1,n,n+1)]
        for rs in ((2,),(2,3),(2,3,5,7)):
            print("diagnostic",run_support(n,S,rs,500),flush=True)
    for n,S in [(hard.N,[set(s) for s in hard.S]),(10000000000000000297649,lift.high_support(10000000000000000297649))]:
        for rs in ((2,),(2,3),(2,3,5,7)):
            print("high diagnostic",run_support(n,S,rs,500),flush=True)
    find_strict()
    print("PASS")
if __name__=="__main__":
    main()
