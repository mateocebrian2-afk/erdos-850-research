"""Full-problem interval exclusion with the new middle-rank signature.
Requires the independently audited quartic enumeration and anchor checks through 5M.
Run without -O, on a platform supporting multiprocessing fork.
"""
import argparse
from math import gcd,prod
from collections import Counter
import multiprocessing as mp
import multi_linked as m
import middle_reconstruct as mid
import support_residue_sieve as s
import verify_smaller as v

BOUND=5000000

def product_sf(F):
    assert gcd(F[0],F[1])==gcd(F[1],F[2])==1
    return prod(F)//gcd(F[0],F[2])**2

def block(ab):
    lo,hi=ab
    c=Counter()
    for x in range(lo,hi+1):
        c["starts"]+=1
        S=tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:
            c["single_support"]+=1;continue
        base=list(v.candidates(x,S,spf))
        c["baseline_candidates"]+=len(base)
        if not base:
            c["baseline_unique"]+=1;continue
        b=[F for F in base if product_sf(F)>BOUND]
        c["partner_quartic_excluded"]+=len(base)-len(b)
        if not b:
            c["partner_quartic_unique"]+=1;continue
        fixed=[F for F in b if s.first_failure(S,F) is None]
        c["fixed_candidates"]+=len(fixed)
        if not fixed:
            c["fixed_unique"]+=1;continue
        mids=[]
        for F in fixed:
            r,y=mid.check(x,S,F,1500)
            if r=="COUNTEREXAMPLE":raise RuntimeError((x,S,F,y))
            c["middle_"+r]+=1
            if r in ("budget","possible"):mids.append(F)
        c["middle_surviving"]+=len(mids)
        if not mids:
            c["middle_unique"]+=1;continue
        remain=[]
        for F in mids:
            reason,rows,choices=m.prepare(x,S,F,spf)
            if reason:
                c["exclude_"+reason]+=1;continue
            c["single_candidates"]+=1
            r,n=m.search(rows,choices)
            if r=="inconsistent":
                c["exclude_multi"]+=1
            else:
                c["multi_"+r]+=1
                remain.append(F)
        c["multi_candidates"]+=len(remain)
        if not remain:
            c["multi_unique"]+=1;continue
        fail=False
        for F in remain:
            for limit in (1500,12000,100000,500000):
                t=v.eliminate(S,F,limit)
                if t!="budget":break
            c["pell_"+t]+=1
            if t=="budget":
                print("UNRESOLVED",x,S,F,flush=True)
                fail=True
        c["unresolved" if fail else "pell_unique"]+=1
    assert c["starts"]==sum(c[k] for k in ("single_support","baseline_unique","partner_quartic_unique","fixed_unique","middle_unique","multi_unique","pell_unique","unresolved"))
    assert c["fixed_candidates"]==sum(c["middle_"+k] for k in ("budget","possible","square_pair","middle_no_rank","middle_rank_incompatible","middle_square_index","middle_parity_rank_coverage","middle_valuation_parity","middle_endpoint_index","endpoint_canonical_class","reconstructed_anchor","reconstructed_missing_prime","reconstructed_outside_prime","reconstructed_parity"))
    assert c["middle_surviving"]==c["middle_budget"]+c["middle_possible"]
    assert c["middle_surviving"]==c["single_candidates"]+sum(c["exclude_"+k] for k in ("support_joint","new_prime","linked_prime"))
    assert c["single_candidates"]==c["multi_candidates"]+c["exclude_multi"]
    assert c["multi_candidates"]==c["multi_possible"]+c["multi_budget"]==sum(c["pell_"+k] for k in ("fundamental_outside_prime","rank_mod_excluded","square_pair","budget"))
    return lo,hi,c

if __name__=="__main__":
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument("--lo",type=int,default=15000001)
    p.add_argument("--hi",type=int,default=16000000)
    p.add_argument("--workers",type=int,default=7)
    p.add_argument("--block-size",type=int,default=100000)
    p.add_argument("--bound",type=int,default=5000000,help="squarefree-product cutoff; needs the matching quartic enumeration and anchor check")
    a=p.parse_args()
    assert 1<=a.lo<=a.hi and a.workers>0 and a.block_size>0
    assert a.bound in (5000000,20000000,100000000), "only the audited cutoffs are allowed"
    BOUND=a.bound
    spf=v.sieve(a.hi+2)
    tasks=[(lo,min(lo+a.block_size-1,a.hi)) for lo in range(a.lo,a.hi+1,a.block_size)]
    totals=Counter();last=a.lo-1
    with mp.get_context("fork").Pool(a.workers) as pool:
        for lo,hi,c in pool.imap(block,tasks):
            assert lo==last+1 and c["starts"]==hi-lo+1
            last=hi;totals.update(c)
            print(lo,hi,sorted(c.items()),flush=True)
    assert last==a.hi and totals["starts"]==a.hi-a.lo+1
    print("TOTALS",sorted(totals.items()),flush=True)
    assert totals["unresolved"]==0
    print("Verified",a.lo,a.hi,"with middle reconstruction and squarefree cutoff",BOUND,"without a partner height cutoff.",flush=True)
