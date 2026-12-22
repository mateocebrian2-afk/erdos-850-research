"""Controlled comparison, unchanged first 100k parity candidates."""
from collections import Counter
import argparse
import middle_rank as m
import verify_smaller as v
import support_residue_sieve as s
import multi_linked as multi
from math import gcd

def run(N,limit):
    C=Counter();examples={};strict={}
    spf=v.sieve(N+2)
    for x in range(1,N+1):
        S=tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:continue
        for F in v.candidates(x,S,spf):
            C["baseline"]+=1
            r,data=m.screen(S,F,limit)
            C["baseline_"+r]+=1
            old=m.endpoint_old(S,F,limit)
            if old=="possible" and r not in ("possible","budget"):
                C["strict_old_endpoint_"+r]+=1
                strict.setdefault(r,(x,S,F))
            if r not in ("possible","budget"):
                examples.setdefault(r,(x,S,F))
            if s.first_failure(S,F):continue
            C["fixed"]+=1;C["fixed_"+r]+=1
            f,rows,choices=multi.prepare(x,S,F,spf)
            if f:continue
            C["single"]+=1;C["single_"+r]+=1
            z,n=multi.search(rows,choices)
            if z=="inconsistent":continue
            C["joint"]+=1;C["joint_"+r]+=1
            if r in ("budget","possible"):
                print("Joint_remaining",x,S,F,r,flush=True)
    for k in sorted(C):print(k,C[k],flush=True)
    print("Examples",examples,flush=True)
    print("Strict witnesses against prior endpoint-only test",strict,flush=True)

if __name__=="__main__":
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument("--N",type=int,default=100000)
    p.add_argument("--limit",type=int,default=1500)
    a=p.parse_args()
    run(a.N,a.limit)
