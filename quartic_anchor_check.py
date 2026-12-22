"""Rule out every anchor from a complete squarefree-product enumeration.

Uses the earlier Størmer plus parity/Pell proof; the partner may be
larger OR smaller. No bound on the anchor's numerical value is needed.
All factorisations performed by exact trial division.
"""
import argparse
from collections import Counter
from itertools import product
from math import gcd,isqrt,prod
import verify_smaller as v

def factor(n):
    assert n>=1
    f=[];p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:n//=p;e+=1
            f.append((p,e))
        p+=1 if p==2 else 2
    if n>1:f.append((n,1))
    return f

def support_data(t):
    fs=tuple(factor(t+i) for i in range(3))
    assert tuple(prod(p**e for p,e in a) for a in fs)==tuple(t+i for i in range(3))
    return tuple(tuple(p for p,e in a) for a in fs),tuple(prod(p for p,e in a if e%2) for a in fs)

def candidates(S,D):
    # Same necessary kernel/local constraints as verify_smaller.candidates,
    # expressed with the factorized squarefree parts of an arbitrary anchor.
    A=v.matrices(S)[0]
    ks=[v.kernel(A[i],len(S[i])) for i in range(3)]
    if sum(bool(ks[i]) for i in range(3))<2:return
    vals=[[prod(p for j,p in enumerate(S[i]) if u>>j&1) for u in v.span(ks[i])] for i in range(3)]
    for a,b,c in product(*vals):
        if a==b or a==c or b==c:continue
        F=tuple(d*w//gcd(d,w)**2 for d,w in zip(D,(a,b,c)))
        if all(v.local(F,S,q) for q in (2,5,7,13,17)):yield F

def load_points(path):
    lines=open(path).read().splitlines()
    N=int(lines[-1].split()[1])
    assert lines[-1]==f"Completed {N}"
    points=[tuple(map(int,l.split()[1:])) for l in lines if l.startswith("Point ")]
    assert len(set(points))==len(points)
    assert all(1<=n<=N and t>0 for n,t,b in points)
    return N,points

def check(path):
    N,points=load_points(path)
    counts=Counter()
    for n,t,b in points:
        S,D=support_data(t)
        assert D[1]==b and b*D[0]*D[2]//gcd(D[0],D[2])**2==n
        counts["anchors"]+=1
        if min(map(len,S))<2:
            counts["singleton"]+=1
            continue
        C=list(candidates(S,D))
        counts["candidates"]+=len(C)
        if not C:
            counts["parity_unique"]+=1
        else:
            failed=False
            for F in C:
                for lim in (1500,12000,100000,500000):
                    reason=v.eliminate(S,F,lim)
                    if reason!="budget":break
                counts["pell_"+reason]+=1
                if reason=="budget":
                    failed=True
                    print("UNRESOLVED",n,t,S,D,F,flush=True)
            counts["unresolved" if failed else "pell_unique"]+=1
        if t>13000000:print("Large_anchor",n,t,S,D,len(C),flush=True)
    assert counts["anchors"]==sum(counts[k] for k in ("singleton","parity_unique","pell_unique","unresolved"))
    assert counts["candidates"]==sum(v for k,v in counts.items() if k.startswith("pell_") and k!="pell_unique")
    print("Totals",sorted(counts.items()),flush=True)
    assert not counts["unresolved"]
    print("All anchors ruled out for D <=",N,flush=True)

if __name__=="__main__":
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument("log",default="quartic_1m.log",nargs="?")
    check(p.parse_args().log)
