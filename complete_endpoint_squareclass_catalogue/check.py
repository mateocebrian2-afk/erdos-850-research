"""Complete finite residue-pair catalogue, independent diagnostic for the
analytic endpoint closure. No height cutoff is used for classification.
"""
from collections import Counter
from itertools import product
from math import gcd

def cycle(a,m):
    assert gcd(a,m)==1
    out=[1];x=a%m
    while x!=1:out.append(x);x=x*a%m
    return out

def group(a,m):
    H={1};queue=[1]
    for x in queue:
        for g in (4,a*a%m):
            y=x*g%m
            if y not in H:H.add(y);queue.append(y)
    return H

def tab(H,a,m,sign):
    out={}
    for x in H:
        for k in range(4):
            y=x*(2 if k&1 else 1)*(a if k&2 else 1)%m
            n=(y-sign)%m
            if n%5==0:out[n]=out.get(n,0)|(1<<k)
    return out

def fullmask(L,R):
    s=0
    for n,a in L.items():
        b=R.get(n,0)
        if b:
            for x,y in product(range(4),repeat=2):
                if a>>x&1 and b>>y&1:s|=1<<(4*x+y)
    return s

def squaremask(s):
    out=0
    for x,y in product(range(4),repeat=2):
        if s>>(4*x+y)&1:out|=1<<(((x^y)&1)+(x&2)+((y&2)<<1))
    return out

def catalogue(m):
    assert m%15==0
    C=cycle(4,m);types=[];by={};res={}
    for a in range(1,m):
        if gcd(a,m)!=1 or a in res:continue
        H=group(a,m);key=(frozenset(H),min(x*a%m for x in H))
        t=by.get(key)
        if t is None:
            t=len(types);by[key]=t
            types.append([a,0,tab(H,a,m,-1),tab(H,a,m,1)])
        for c in C:
            b=a*c%m
            assert b not in res
            res[b]=t;types[t][1]+=1
    assert sum(t[1] for t in types)==len(res)
    # Independent cycle-product audit at each type representative.
    for a,_,L,R in types:
        H={x*y%m for x in C for y in cycle(a*a,m)}
        assert tab(H,a,m,-1)==L and tab(H,a,m,1)==R
    return res,types

def hist_odd(m):
    res,types=catalogue(m);h=Counter();rtypes=0
    for (_,lc,L,_),(_,rc,_,R) in product(types,repeat=2):
        s=fullmask(L,R);h[s]+=lc*rc
        if squaremask(s).bit_count()>1:rtypes+=1
    assert sum(h.values())==len(res)**2
    cnt=Counter()
    for s,k in h.items():cnt[squaremask(s).bit_count()]+=k
    print("ODD",m,"units",len(res),"types",len(types),"residual type pairs",rtypes,
          "squareclass histogram",[cnt[i] for i in range(3)],flush=True)
    return h,res,types

def uncompressed_audit(m,res,types):
    # Direct enumeration of exponent parities and actual residues,
    # independent of the quotient-by-4 compression.
    for a in res:
        H={x*y%m for x in cycle(4,m) for y in cycle(a*a,m)}
        L,R=tab(H,a,m,-1),tab(H,a,m,1)
        assert [L,R]==types[res[a]][2:]
    print("UNCOMPRESSED AUDIT",m,len(res),flush=True)

def two_table(p,k,sign):
    m=2**k;H=cycle(p*p,m);out={}
    for mask in range(4):
        # For a>=k, both parities are represented by k,k+1.
        for a in range(1,k+2):
            if a%2!=(mask&1):continue
            for x in H:
                v=0 if a>=k else 2**a*x*(p if mask&2 else 1)%m
                n=(v-sign)%m
                out[n]=out.get(n,0)|(1<<mask)
    return out

def hist_two(k):
    m=2**k;P=range(1,m,2)
    L=[two_table(p,k,-1) for p in P];R=[two_table(p,k,1) for p in P]
    out=Counter(fullmask(a,b) for a,b in product(L,R))
    assert sum(out.values())==2**(2*k-2)
    return out

def combine(a,b):
    h=Counter()
    for (x,c),(y,d) in product(a.items(),b.items()):
        h[squaremask(x&y).bit_count()]+=c*d
    return [h[i] for i in range(9)]

def audit_two(k):
    m=2**k
    for p in range(1,m,2):
        for sign in (-1,1):
            t={}
            # Powers mod 2^k repeat with an even period dividing 2^k.
            for a,b in product(range(1,k+2),range(1,m+1)):
                n=(pow(2,a,m)*pow(p,b,m)-sign)%m
                mask=a%2+2*(b%2)
                t[n]=t.get(n,0)|(1<<mask)
            assert t==two_table(p,k,sign)
    print("2-ADIC DIRECT AUDIT",k,"PASS",flush=True)

def residual_arithmetic_audit():
    # Finite checks used in the theorem proof, not a proof by search.
    assert {pow(a,2,5) for a in range(5)}=={0,1,4}
    assert [pow(2,i,5) for i in range(4)]==[1,2,4,3]
    assert [pow(3,i,5) for i in range(4)]==[1,3,4,2]
    assert [pow(3,i,16) for i in range(4)]==[1,3,9,11]
    assert pow(3,4,16)==1 and pow(3,2,9)==0
    # Positive Ljunggren exceptional solution and its two centers.
    assert (3**5-1)//(3-1)==11**2
    assert 2*11+1==23 and 2*3**5-1==485 and 23%5!=0
    print("LJUNGGREN EXCEPTION",23,485,"not both divisible by 5",flush=True)

def main():
    H={}
    for m in (15,195,1365,4095,7995,69615):
        h,res,types=hist_odd(m);H[m]=h
        if m<=195:uncompressed_audit(m,res,types)
        del res,types
    for k in (3,4,5):audit_two(k)
    t=hist_two(8)
    for m,h in H.items():
        z=combine(h,t)
        print("CRT COMBINED",m,256,z[:3],"total",sum(z),flush=True)
    assert combine(H[69615],t)[:3]==[12032099640576,468920017152,23104977408]
    assert not any(combine(H[69615],t)[3:])
    residual_arithmetic_audit()
    print("PASS")
if __name__=="__main__":
    main()
