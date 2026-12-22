"""Simultaneous external-prime constraints for the full Erdos #850 problem.

Uses Luis Cebrian Fraile's exact residue and affine support systems unchanged.
Every rejection is an inconsistency of necessary congruences. A search budget
is *never* a rejection. No bound on y.
"""
import argparse
from collections import Counter
from itertools import combinations, product
from math import prod
import linked_exponent_sieve as l
import support_residue_sieve as s
import verify_smaller as v

def prepare(x,S,F,spf,external=l.EXTERNAL):
    fmask,W,rows=l.candidate_data(x,S,F,spf)
    if not all(l.feasible(r) for r in rows):
        return "support_joint",rows,()
    choices=[]
    union=set().union(*S)
    for q in external:
        if q in union:continue
        targets=l.allowed_start_residues(x,S,fmask,W,rows,q)
        if not targets:
            return ("linked_prime" if s.possible(S,fmask,q) else "new_prime"),rows,()
        k=l.exponent(q)
        A=[];B=[];inv=[]
        for i in range(3):
            logs=tuple(l.log2(p%q,q) for p in S[i])
            A.append(tuple(2*a for a in logs))
            B.append(sum(a*b for a,b in zip(logs,W[i])))
            inv.append(pow((x+i)%q,-1,q))
        T=sorted({tuple(l.log2((t+i)*inv[i]%q,q) for i in range(3)) for t in targets})
        # Distinct start residues can induce the same projected character tuple.
        choices.append((q,tuple(tuple((A[i],t[i]-B[i],k) for i in range(3)) for t in T)))
    return None,rows,tuple(sorted(choices,key=lambda item:(len(item[1]),-l.exponent(item[0]),item[0])))

def append(rows,target):
    new=tuple(r+(t,) for r,t in zip(rows,target))
    return new if all(l.feasible(r) for r in new) else None

def search(rows,choices,budget=10000):
    """Return possible / inconsistent / budget, and number of branches tested."""
    n=0
    def dfs(R,j):
        nonlocal n
        if j==len(choices):return "possible"
        for target in choices[j][1]:
            if n==budget:return "budget"
            n+=1
            r=append(R,target)
            if r is not None:
                result=dfs(r,j+1)
                if result!="inconsistent":return result
        return "inconsistent"
    return dfs(rows,0),n

def classify(x,S,F,spf,budget=10000,pairs=True):
    reason,rows,choices=prepare(x,S,F,spf)
    if reason:return reason,None,0
    if pairs:
        for a,b in combinations(choices,2):
            # All pairs are tested unless too large. A skipped pair is not an exclusion.
            if len(a[1])*len(b[1])>256:continue
            if search(rows,(a,b),budget=10000)[0]=="inconsistent":
                return "pair", (a[0],b[0]),0
    result,n=search(rows,choices,budget)
    return ("joint" if result=="inconsistent" else result),tuple(q for q,_ in choices),n

def scan(lo,hi):
    spf=v.sieve(hi+2)
    C=Counter();examples={};survivors=[]
    for x in range(lo,hi+1):
        C["starts"]+=1
        S=tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:continue
        status=set()
        for F in v.candidates(x,S,spf):
            C["baseline_candidates"]+=1;status.add("baseline")
            if s.first_failure(S,F):continue
            C["fixed_candidates"]+=1;status.add("fixed")
            r,Q,n=classify(x,S,F,spf)
            C[r]+=1
            if r in ("support_joint","new_prime","linked_prime"):continue
            C["single_candidates"]+=1;status.add("single")
            examples.setdefault(r,(x,S,F,Q,n))
            if r=="pair":continue
            C["pair_candidates"]+=1;status.add("pair")
            if r=="joint":continue
            C["joint_candidates"]+=1;status.add("joint")
            survivors.append((x,S,F,r,n))
        for st in status:C[st+"_starts"]+=1
    assert C["fixed_candidates"]==sum(C[k] for k in ("support_joint","new_prime","linked_prime","pair","joint","possible","budget"))
    print("Range",lo,hi,flush=True)
    for k in sorted(C):print(k,C[k],flush=True)
    print("Examples",examples,flush=True)
    for row in survivors:print("Survivor",row,flush=True)
    return C

def positive_controls():
    spf=v.sieve(2002)
    for x in range(1,2001):
        S=tuple(v.support(x+i,spf) for i in range(3))
        F=tuple(prod(v.sf(x+i,spf)) for i in range(3))
        why,rows,choices=prepare(x,S,F,spf)
        assert why is None
        # The zero exponent-difference vector is a genuine solution.
        assert all(l.feasible(r) for r in rows)
        for q,targets in choices:
            assert any(all(b%(1<<k)==0 for a,b,k in t) for t in targets)
        assert search(rows,choices,10000)[0]!="inconsistent"
    print("2000 realized starts retained.",flush=True)

if __name__=="__main__":
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument("--lo",type=int,default=1)
    p.add_argument("--hi",type=int,default=100000)
    p.add_argument("--controls",action="store_true")
    args=p.parse_args()
    assert 1<=args.lo<=args.hi
    if args.controls:positive_controls()
    scan(args.lo,args.hi)
