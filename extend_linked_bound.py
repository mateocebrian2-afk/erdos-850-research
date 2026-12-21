"""Verify a contiguous smaller-start interval using both new sieves
and the upstream exact Pell test. No partner height cutoff."""
from collections import Counter
import multiprocessing as mp
import argparse
import linked_exponent_sieve as l
import support_residue_sieve as s
import verify_smaller as v

def block(ab):
    lo,hi=ab;c=Counter()
    for x in range(lo,hi+1):
        c["starts"]+=1
        S=tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:
            c["single"]+=1;continue
        base=list(v.candidates(x,S,spf))
        c["baseline_candidates"]+=len(base)
        if not base:
            c["baseline_unique"]+=1;continue
        fixed=[F for F in base if s.first_failure(S,F) is None]
        c["fixed_candidates"]+=len(fixed)
        if not fixed:
            c["fixed_unique"]+=1;continue
        linked=[F for F in fixed if l.first_failure(x,S,F,spf) is None]
        c["linked_candidates"]+=len(linked)
        if not linked:
            c["linked_unique"]+=1;continue
        fail=False
        for F in linked:
            for limit in (1500,12000,100000,500000):
                t=v.eliminate(S,F,limit)
                if t!="budget":break
            c["pell_"+t]+=1
            if t=="budget":
                print("UNRESOLVED",x,S,F,flush=True)
                fail=True
        c["unresolved" if fail else "pell_unique"]+=1
    assert c["starts"]==sum(c[k] for k in ("single","baseline_unique","fixed_unique","linked_unique","pell_unique","unresolved"))
    assert c["linked_candidates"]==sum(c[k] for k in ("pell_fundamental_outside_prime","pell_rank_mod_excluded","pell_square_pair","pell_budget"))
    return lo,hi,c

if __name__=="__main__":
    assert __debug__
    a=argparse.ArgumentParser()
    a.add_argument("--lo",type=int,default=11000001)
    a.add_argument("--hi",type=int,default=12000000)
    a.add_argument("--workers",type=int,default=6)
    a.add_argument("--block-size",type=int,default=100000)
    args=a.parse_args()
    assert 1<=args.lo<=args.hi and args.workers>0 and args.block_size>0
    spf=v.sieve(args.hi+2)
    tasks=[(lo,min(lo+args.block_size-1,args.hi)) for lo in range(args.lo,args.hi+1,args.block_size)]
    totals=Counter();last=args.lo-1
    with mp.get_context("fork").Pool(args.workers) as pool:
        for lo,hi,c in pool.imap(block,tasks):
            assert lo==last+1 and c["starts"]==hi-lo+1
            last=hi;totals.update(c)
            print(lo,hi,sorted(c.items()),flush=True)
    assert last==args.hi and totals["starts"]==args.hi-args.lo+1
    print("TOTALS",sorted(totals.items()),flush=True)
    assert totals["unresolved"]==0
    print("Verified",args.lo,args.hi,"without a partner height cutoff.",flush=True)
