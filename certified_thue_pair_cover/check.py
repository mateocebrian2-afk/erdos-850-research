"""Exact cubic Thue pair-cover solver for fixed support triples.

GP is an external certified solver; never interpret timeout/error as empty."""
import sys
import importlib.util
from pathlib import Path
from math import gcd,prod
from itertools import product
from collections import deque
import ast, subprocess, time, random
from functools import lru_cache

root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("lift270",root/"joint_primary_mask_lifting"/"check.py")
lift=importlib.util.module_from_spec(spec);spec.loader.exec_module(lift)

def cube_root(v):
    assert v>=0
    lo,hi=0,1<<((v.bit_length()+2)//3)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**3<=v:lo=m
        else:hi=m-1
    assert lo**3<=v<(lo+1)**3
    return lo

@lru_cache(maxsize=20000)
def small_witness(A,B,limit=96):
    """Return known signed solution/empty; None means no conclusion.
    Bennett: at most one positive solution of |B*v^3-A*u^3|=1."""
    if gcd(A,B)>1 or A==B:return []
    for u in range(1,limit+1):
        for d in (1,-1):
            t=A*u**3+d
            if t<=0 or t%B:continue
            v=cube_root(t//B)
            if v>0 and B*v**3-A*u**3==d:
                return [(u,v)] if d==1 else []
    # Search by the other cube base as well.
    for v in range(1,limit+1):
        for d in (1,-1):
            t=B*v**3-d
            if t<=0 or t%A:continue
            u=cube_root(t//A)
            if u>0 and B*v**3-A*u**3==d:
                return [(u,v)] if d==1 else []
    return None

def gp_solutions(poly,rhs,timeout=12):
    """Returns ALL signed integer pairs or None. Flag 1 is essential."""
    script=f't=thueinit({poly},1); w=thue(t,{rhs}); print("RESULT:",w); print("DONE"); quit()\n'
    try:
        r=subprocess.run(["gp","-q","-f","-s","128M"],input=script,
                         text=True,capture_output=True,timeout=timeout)
    except (subprocess.TimeoutExpired,OSError):
        return None
    if r.returncode or "DONE" not in r.stdout or "***" in r.stderr:return None
    line=next((x[7:] for x in r.stdout.splitlines() if x.startswith("RESULT:")),None)
    if line is None:return None
    try:
        ans=ast.literal_eval(line.strip())
    except (ValueError,SyntaxError):return None
    if not isinstance(ans,list) or any(not isinstance(p,list) or len(p)!=2 or
                                      not all(type(v)==int for v in p) for p in ans):
        return None
    return [tuple(p) for p in ans]

@lru_cache(maxsize=10000)
def solve_pair(A,B):
    r=small_witness(A,B)
    if r is not None:return "Bennett/small",r
    # Positive solution is (u,v); GP variables are (v,u).
    ans=gp_solutions(f"{B}*x^3-{A}",1)
    if ans is None:return "unknown",None
    assert all(B*v**3-A*u**3==1 for v,u in ans)
    pos=sorted({(u,v) for v,u in ans if u>0 and v>0})
    assert len(pos)<=1
    return "PARI unconditional",pos

def check_monic(A,B):
    # Independent representation: (B*v)^3-A*B^2*u^3=B^2.
    r=gp_solutions(f"x^3-{A*B**2}",B**2)
    if r is None:return None
    assert all(x**3-A*B**2*u**3==B**2 for x,u in r)
    return sorted({(u,x//B) for x,u in r if x>0 and u>0 and x%B==0})

def coefficient(N,i,ps,z):
    return prod(p**((lift.val(N+i-1,p)+e)%3) for p,e in zip(ps,z))

def weighted_cover(edges,w):
    """Integral s-t max flow/min cut for bipartite coefficient-pair cover."""
    left=sorted({l for l,r in edges});right=sorted({r for l,r in edges})
    nodes=[None]+left+right+[None]
    idx={v:i for i,v in enumerate(nodes) if v is not None}
    s=0;t=len(nodes)-1;G=[[] for _ in nodes]
    def add(a,b,c):
        G[a].append([b,c,len(G[b])])
        G[b].append([a,0,len(G[a])-1])
    inf=1+sum(w[v] for v in left+right)
    for v in left:add(s,idx[v],w[v])
    for v in right:add(idx[v],t,w[v])
    for a,b in edges:add(idx[a],idx[b],inf)
    flow=0
    while True:
        lev=[-1]*len(nodes);lev[s]=0;Q=deque([s])
        while Q:
            a=Q.popleft()
            for b,c,_ in G[a]:
                if c and lev[b]<0:lev[b]=lev[a]+1;Q.append(b)
        if lev[t]<0:break
        it=[0]*len(nodes)
        def dfs(a,lim):
            if a==t:return lim
            while it[a]<len(G[a]):
                edge=G[a][it[a]];b,c,k=edge
                if c and lev[b]==lev[a]+1:
                    d=dfs(b,min(lim,c))
                    if d:
                        edge[1]-=d;G[b][k][1]+=d
                        return d
                it[a]+=1
            return 0
        while True:
            d=dfs(s,inf)
            if not d:break
            flow+=d
    cover={v for v in left if lev[idx[v]]<0}|{v for v in right if lev[idx[v]]>=0}
    assert all(a in cover or b in cover for a,b in edges)
    assert sum(w[v] for v in cover)==flow
    return cover,flow

def pair_weight(node):
    _,A,B=node
    if gcd(A,B)>1 or A==B or abs(A-B)==1:return 1
    return 1000+A.bit_length()+B.bit_length()

def exact_support(n,S):
    if n<1:return False
    for p in S:
        if n%p:return False
        while n%p==0:n//=p
    return n==1

def matches(M,S):
    return M>=2 and all(exact_support(M+i-1,s) for i,s in enumerate(S))

def lazy_filter_pairs(records,maps,order):
    """One exact three-way join expressed as pair -> bitset of third masks."""
    i,j,k=order
    cache={}
    out={}
    for (a,b),possible in records.items():
        inter=maps[i][a]&maps[j][b]
        if not inter:continue
        if inter not in cache:
            cache[inter]=sum(1<<t for t,c in enumerate(maps[k]) if inter&c)
        keep=possible&cache[inter]
        if keep:out[a,b]=keep
    return out

def lazy_cubic_edges(N,S,focus=True,max_seconds=35):
    """Avoid full triple materialization: retain consistent third mask bitsets.
    A cutoff leaves a safe superset of surviving masks, never an exclusion."""
    union=set.union(*S)
    ps=[sorted(s) for s in S]
    lists=[lift.masks_at(s,union,3,1) for s in S]
    if any(v is None for v in lists):return None,None,None
    i,j=min(((0,1),(1,2)),key=lambda ij:len(lists[ij[0]])*len(lists[ij[1]]))
    k=3-i-j
    if len(lists[i])*len(lists[j])>20000 or len(lists[k])>20000:return None,None,None
    allthird=(1<<len(lists[k]))-1
    nonzero=sum(1<<t for t,z in enumerate(lists[k]) if any(z))
    records={}
    for a,z in enumerate(lists[i]):
        for b,w in enumerate(lists[j]):
            n=int(any(z))+int(any(w))
            poss=allthird if n==2 else nonzero if n==1 else 0
            if poss:records[a,b]=poss
    stats=[(len(records),sum(x.bit_count() for x in records.values()))]
    start=time.monotonic()
    oldp,oldlim=lift.PRIMES,lift.MOD_LIMIT
    if focus:
        lift.PRIMES=lift.prime_list(2000);lift.MOD_LIMIT=4096
    try:
        # Small powers first, then larger powers/primes to avoid large bitsets
        # while many masks are still live. The list is a set of necessary tests.
        mods=sorted(lift.moduli(union,3),key=lambda a:a[0]**a[1])
        for q,s in mods:
            if not records or time.monotonic()-start>max_seconds:break
            maps=[[lift.mask_bits(N,a-1,ps[a],z,q,s,3) for z in lists[a]] for a in range(3)]
            records=lazy_filter_pairs(records,maps,(i,j,k))
            state=(len(records),sum(x.bit_count() for x in records.values()))
            if state!=stats[-1]:stats.append(state)
    finally:
        lift.PRIMES,lift.MOD_LIMIT=oldp,oldlim
    coeffs=[[coefficient(N,a,ps[a],z) for z in lists[a]] for a in range(3)]
    if not records:return set(),None,stats
    if sum(x.bit_count() for x in records.values())<=50000:
        edges=set()
        for (a,b),poss in records.items():
            while poss:
                t=(poss&-poss).bit_length()-1;poss&=poss-1
                ids=[0,0,0];ids[i]=a;ids[j]=b;ids[k]=t
                A,B,C=[coeffs[v][ids[v]] for v in range(3)]
                edges.add(((0,A,B),(1,B,C)))
        return edges,None,stats
    pairs={(i,coeffs[i][a],coeffs[j][b]) for a,b in records}
    return None,pairs,stats

def make_edges(N,S,focus=True):
    union=set.union(*S)
    ps=[sorted(s) for s in S]
    tr,stats=lift.filter_level(N,S,3,1)
    if focus and tr!=[]:
        oldp,oldlim=lift.PRIMES,lift.MOD_LIMIT
        lift.PRIMES=lift.prime_list(2000);lift.MOD_LIMIT=4096
        try:
            t2,s2=lift.filter_level(N,S,3,1)
            if t2 is not None:tr,stats=t2,s2
        finally:lift.PRIMES, lift.MOD_LIMIT=oldp,oldlim
    if tr is not None:
        coeffs={tuple(coefficient(N,i,ps[i],z) for i,z in enumerate(t)) for t in tr}
        edges={((0,a,b),(1,b,c)) for a,b,c in coeffs}
        return edges,None,stats
    # A complete lazy join can preserve the third mask without materializing triples.
    edges,pairs,stats=lazy_cubic_edges(N,S,focus)
    if edges is not None or pairs is not None:return edges,pairs,stats
    # Otherwise retain all independent pair projections from the exact primary
    # kernel, ignoring unavailable local tests.
    lists=[lift.masks_at(s,union,3,1) for s in S]
    plans=[]
    for i in (0,1):
        if lists[i] is None or lists[i+1] is None:continue
        A={coefficient(N,i,ps[i],z) for z in lists[i]}
        B={coefficient(N,i+1,ps[i+1],z) for z in lists[i+1]}
        if len(A)*len(B)<=10000:
            pairs={(i,a,b) for a,b in product(A,B)}
            plans.append((len(pairs),pairs))
    if not plans:return None,None,None
    return None,min(plans,key=lambda t:t[0])[1],None

def solve_support(N,S,focus=True,budget=40,max_seconds=100,trace=False):
    edges,pairs,stats=make_edges(N,S,focus)
    if edges==set():return {"N":N,"status":"local cubic","stats":stats}
    if edges is None and pairs is None:return {"N":N,"status":"cap"}
    if edges is not None:
        vertices={v for e in edges for v in e}
        w={v:pair_weight(v) for v in vertices}
        cover,cost=weighted_cover(edges,w)
        original=(len(edges),len({a for a,b in edges}),len({b for a,b in edges}),len(cover),cost)
        pending=set(cover)
    else:
        original=(len(pairs),)
        pending=set(pairs)
    done=set();tried=set();found=set();audit=[];start=time.monotonic()
    while pending and len(tried)<budget and time.monotonic()-start<max_seconds:
        node=min(pending,key=lambda v:(pair_weight(v),v))
        pending.remove(node)
        if node in tried:continue
        tried.add(node);i,A,B=node
        kind,sol=solve_pair(A,B)
        if sol is not None:
            done.add(node)
            for u,v in sol:
                M=A*u**3-i+1
                assert M+i==B*v**3
                if M!=N and matches(M,S):found.add(M)
        audit.append((node,kind,sol))
        if not pending and edges is not None:
            uncovered={(a,b) for a,b in edges if a not in done and b not in done}
            for a,b in uncovered:
                if a not in tried:pending.add(a)
                if b not in tried:pending.add(b)
    missing=(sum(a not in done and b not in done for a,b in edges)
             if edges is not None else len(pairs-done))
    out={"N":N,"status":"MATCH" if found else ("closed" if not missing else "incomplete"),
         "projections":original,"tried":len(tried),"done":len(done),"missing":missing,
         "methods":{k:sum(r[1]==k for r in audit) for k in {r[1] for r in audit}},
         "found":sorted(found),"local_stats":stats}
    if trace:out["audit"]=audit
    return out

def audits():
    rng=random.Random(850)
    count=0
    for n in range(1,5):
        for k in range(1,5):
            left=[(0,a,1) for a in range(n)];right=[(1,1,b) for b in range(k)]
            for _ in range(10):
                E={(a,b) for a,b in product(left,right) if rng.randrange(2)}
                V=sorted({v for e in E for v in e})
                w={v:rng.randrange(1,12) for v in V}
                c,z=weighted_cover(E,w)
                want=min(sum(w[v] for v,t in zip(V,mask) if t)
                         for mask in product((0,1),repeat=len(V))
                         if all(mask[V.index(a)] or mask[V.index(b)] for a,b in E))
                assert z==want
                count+=1
    print("minimum weight cover audits",count)
    for _ in range(200):
        n=[rng.randrange(1,6) for i in range(3)]
        order=(0,1,2) if rng.randrange(2) else (1,2,0)
        i,j,k=order
        records={(a,b):2**n[k]-1 for a in range(n[i]) for b in range(n[j])}
        want=set(product(*(range(x) for x in n)))
        for __ in range(4):
            maps=[[rng.randrange(32) for a in range(x)] for x in n]
            records=lazy_filter_pairs(records,maps,order)
            want={z for z in want if maps[0][z[0]]&maps[1][z[1]]&maps[2][z[2]]}
            got={(a,b,c) if order==(0,1,2) else (c,a,b)
                 for (a,b),v in records.items() for c in range(n[k]) if v>>c&1}
            assert got==want
    print("lazy join audits",200)
    # Independent nonmonic/monic PARI representations, deliberately solve
    # entries even when the small-witness routine already decides them.
    for A,B in ((1,2),(2,3),(3,2),(25,26),(5,7),(9,2),(172225,2)):
        ans=gp_solutions(f"{B}*x^3-{A}",1)
        assert ans is not None,(A,B)
        assert all(B*v**3-A*u**3==1 for v,u in ans)
        pos=sorted({(u,v) for v,u in ans if min(u,v)>0})
        r=check_monic(A,B)
        assert r is not None and r==pos,(A,B,r,pos)
    print("7 independent PARI representation checks")

def main():
    audits()
    # Known local residual resolved independently by the pair cover.
    S=[{2,3,23},{5,83},{2,13}]
    check=solve_support(415,S,trace=True)
    assert check["status"]=="closed",check
    print("residual 415 exact pair solver",check)
    # Moderate method-comparison sample, stopping rather than declaring
    # exclusions from any unsolved mask.
    if '--quick' not in sys.argv:
        bound=100000
        s=lift.spf(bound+1)
        rank=local=0;resids=closed=0
        for N in range(10001,bound+1):
            S=[lift.support(v,s) for v in (N-1,N,N+1)]
            flags,_=lift.evaluate(S)
            if flags[2]:rank+=1;continue
            if lift.certificate(N,S):local+=1;continue
            resids+=1
            check=solve_support(N,S,budget=24,trace=True,max_seconds=25)
            print("moderate residual",check)
            if check["status"] in ("closed","local cubic"):closed+=1
            if resids>=8:break
        print("moderate examined/rank/local/residual/closed",N-10000,rank,local,resids,closed)
    else:
        print('moderate full comparison omitted in quick mode; reproduce without --quick')
    # Adversarial high supports: both endpoints have seven prescribed odd
    # primes. This is a finite sample, not a consecutive interval.
    A=prod((3,5,7,11,13,17,19));B=prod((23,29,31,37,41,43,47))
    R=A*B;N0=(1+A*((-2)*pow(A,-1,B)%B))%R
    N0+=max(0,(5*10**18-N0+R-1)//R)*R
    if N0%2==0:N0+=R
    tried=0;complete=0
    for j in range(14):
        N=N0+2*j*R
        if N>=2**64-1:break
        S=lift.high_support(N)
        if S is None:continue
        assert A and (N-1)%A==0 and (N+1)%B==0
        flags,_=lift.evaluate(S)
        if flags[2] or lift.certificate(N,S):continue
        tried+=1
        check=solve_support(N,S,budget=12,focus=True,trace=True,max_seconds=25)
        print("HIGH adversarial residual",N,list(map(sorted,S)),check)
        if check["status"] in ("closed","local cubic"):complete+=1
        if tried>=3:break
    print("high residual tried/closed",tried,complete)
    print("PASS")
if __name__=="__main__":
    main()
