"""Absolute signature atlas for a variable rank-six support family.

No bound on integers or primes in the theorem. Finite modular group
enumeration only; Størmer separation is an explicit external theorem.
"""
from itertools import product
from math import gcd,lcm,prod

REF=((2,431),(3,5,23),(2,863))
Q=127*109*67*73
EXPECTED_BASE=[
 (1725,2,5,3),(18268410,2,7,3),(30983490,2,0,3),
 (48144495,2,4,3),(84849225,2,3,0),(127027695,2,6,3),
 (132426465,2,5,3),(148881045,2,0,3),(182330265,2,7,0),
 (188048790,2,3,0),(253858065,2,4,0),(346998450,2,7,0),
 (377447565,2,6,3),(409706055,2,2,3),(458602665,2,7,3),
 (465771930,2,2,3),(590360790,2,1,0),(654050640,2,2,3),
 (703996950,2,5,3),(705548565,2,4,3),(725838870,2,0,3),
 (767575515,2,0,3),(812124885,2,6,0),(925422720,2,5,3),
 (965990595,2,1,0)]
def reps(ps):
    return [prod(p for j,p in enumerate(ps) if a>>j&1) for a in range(1<<len(ps))]

def even_group(ps,m):
    """Closure of even powers in a finite group: exact, not capped."""
    assert all(gcd(p,m)==1 for p in ps)
    gs=[p*p%m for p in ps]
    H={1};queue=[1]
    for x in queue:
        for g in gs:
            y=x*g%m
            if y not in H:H.add(y);queue.append(y)
    assert len(queue)==len(H)
    return H

def cosets_distinct(ps,m,H):
    a=reps(ps)
    return all(x*pow(y,-1,m)%m not in H for i,x in enumerate(a) for y in a[i+1:])

def endpoint(ps,m,sign,H):
    # N is 0 mod 15. For the left sign=-1, right sign=+1.
    d={}
    for b,c in enumerate(reps(ps)):
        for x in H:
            v=x*c%m
            if v%15!=sign%15:continue
            n=(v-sign)%m
            d[n]=d.get(n,0)|(1<<b)
    return d

def atlas(Q0):
    m=15*Q0
    Hl=even_group(REF[0],m);Hr=even_group(REF[2],m)
    left=endpoint(REF[0],m,-1,Hl);right=endpoint(REF[2],m,1,Hr)
    common=sorted(left.keys()&right.keys())
    dl=cosets_distinct(REF[0],m,Hl);dr=cosets_distinct(REF[2],m,Hr)
    sizes=[len(Hl),0,len(Hr)]
    del Hl,Hr
    Hc=even_group(REF[1],Q0);sizes[1]=len(Hc)
    dc=cosets_distinct(REF[1],Q0,Hc)
    inv=[pow(c,-1,Q0) for c in reps(REF[1])]
    cases=[]
    for n in common:
        for b,w in enumerate(inv):
            if n*w%Q0 not in Hc:continue
            cases.extend((n,a,b,c) for a in range(4) if left[n]>>a&1
                         for c in range(4) if right[n]>>c&1)
    print("ATLAS",Q0,"even group sizes",sizes,"distinct parity cosets",[dl,dc,dr],
          "endpoint sizes",len(left),len(right),"intersection",len(common),
          "cases",len(cases),"parities",sorted(set(t[1:] for t in cases)),flush=True)
    assert dl and dc and dr
    return sorted(cases),sizes

def part(q,r):
    h=q-1
    while h%r==0:h//=r
    return h
def proj(x,q,r):return pow(x,part(q,r),q)
def local_base_exponents(n,i,r,mask,mod):
    ps=REF[i]
    qs=[127,109,67,73] if i==1 else [3,5,127,109,67,73]
    qs=[q for q in qs if (q-1)%r==0]
    target=[proj(n+i-1,q,r) for q in qs]
    rows=[[proj(p,q,r) for p in ps] for q in qs]
    # Enumerate only 2/3-primary exponent parts, since q=7 has order 6.
    return [z for z in product(range(mod),repeat=len(ps))
            if (r!=2 or sum((x%2)<<j for j,x in enumerate(z))==mask)
            and all(prod(pow(p,a,q) for p,a in zip(row,z))%q==v
                    for row,q,v in zip(rows,qs,target))]
def independent_extend(cases):
    out=[]
    for n,*mask in cases:
        vals=[]
        for i in range(3):
            sets=[]
            for r,mod in ((2,8),(3,27)):
                Z=local_base_exponents(n,i,r,mask[i],mod)
                assert Z
                sets.append({prod(pow(proj(p,7,r),a,7) for p,a in zip(REF[i],z))%7
                             for z in Z})
            vals.append(sets)
        for t in (2,3,4,5):
            if all(proj(t+i-1,7,r) in vals[i][j]
                   for i in range(3) for j,r in enumerate((2,3))):
                # CRT with M=15Q; this is the unique lift mod 7M.
                m=15*Q
                w=n+m*((t-n)*pow(m,-1,7)%7)
                assert w%7==t and w%m==n
                out.append((w,*mask))
    print("INDEPENDENT PRIMARY EXTENSION",sorted(out),flush=True)
    return sorted(out)

def typemap(a,b,c,u,v,w):
    # Bits for reference prime 431,23,863 are respectively 2,4,2.
    return ((a&1)^(u if a&2 else 0),
            (b&3)^(v if b&4 else 0),
            (c&1)^(w if c&2 else 0))

def audit_types():
    good=[]
    for u,v,w in product(range(4),range(8),range(4)):
        pre=[(a,b,c) for a,b,c in product(range(4),range(8),range(4))
             if typemap(a,b,c,u,v,w)==(2,5,3)]
        assert len(pre)<=1
        if pre:
            assert u&2 and v&4 and w&2
            good.append((u,v,w,pre[0]))
    assert len(good)==16 # 2*4*2 invertible signatures
    print("VARIABLE TYPE AUDIT",len(good),"of 128 types allow parity, always unique",flush=True)


def small_endpoint_atlas():
    """Stronger two-prime family, no center support condition at all."""
    m=15*13*41
    assert m==7995
    ls=[]
    for ps,sign,order in ((REF[0],-1,(30,30)),(REF[2],1,(30,10))):
        H=even_group(ps,m)
        # Independent direct cycle-product enumeration checks the group.
        for p,o in zip(ps,order):
            assert pow(p*p,o,m)==1
            assert all(pow(p*p,k,m)!=1 for k in range(1,o))
        other={pow(ps[0]*ps[0],i,m)*pow(ps[1]*ps[1],j,m)%m
               for i,j in product(range(order[0]),range(order[1]))}
        assert H==other and cosets_distinct(ps,m,H)
        tab=[]
        for k,c in enumerate(reps(ps)):
            tab.extend(((x*c-sign)%m,k) for x in H if (x*c-sign)%5==0)
        ls.append(sorted(tab))
        print("SMALL ENDPOINT",ps,"even group",len(H),"candidate entries",len(tab),flush=True)
    # This intersection uses only N=0 mod 5, not N=0 mod 3,
    # and no constraint on the support of N itself.
    pairs=sorted((n,a,b) for n,a in ls[0] for t,b in ls[1] if n==t)
    assert pairs==[(1725,2,3),(3630,2,3)]
    print("SMALL FAMILY COMPLETE ENDPOINT ATLAS",pairs,flush=True)

def main():
    small_endpoint_atlas()
    base,bs=atlas(Q)
    assert base==EXPECTED_BASE and bs==[149688,1347192,149688]
    indep=independent_extend(base)
    assert indep and all(t[1:]==(2,5,3) for t in indep)
    final,fs=atlas(7*Q)
    assert final==indep
    audit_types()
    print("FULL GROUP RESIDUE CLASSES", [fs[0]*4,fs[1]*8,fs[2]*4],flush=True)
    print("FINAL",final,"PASS",flush=True)
if __name__=="__main__":
    main()
