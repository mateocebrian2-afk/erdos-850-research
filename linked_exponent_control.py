"""Controlled comparison of fixed sieve, upstream linked support parity,
extra prime moduli without linkage, and externally linked characters."""
from collections import Counter
import argparse
import linked_exponent_sieve as l
import support_residue_sieve as old
import verify_smaller as v
import legendre_rank_check as rank

def scan(hi):
    spf=v.sieve(hi+2)
    c=Counter();examples=[]
    for x in range(1,hi+1):
        S=tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S))<2:continue
        base=[F for F in v.candidates(x,S,spf) if old.first_failure(S,F) is None]
        if not base:continue
        c["fixed_starts"]+=1
        c["fixed_candidates"]+=len(base)
        union=set().union(*S)
        qs=[q for q in l.EXTERNAL if q not in union]
        lifted=rank.lifted_matrices(S)
        spans=[set(v.span(lifted[i])) for i in range(3)]
        any_rank=any_unlinked=any_linked=False
        for F in base:
            bits,W,rows=l.candidate_data(x,S,F,spf)
            joint=all(l.feasible(r) for r in rows)
            # Directly compare to Mateo's original lifted kernel.
            assert joint==all(sum(b<<j for j,b in enumerate(W[i])) in spans[i] for i in range(3)),(x,S,F)
            if not joint:continue
            any_rank=True;c["rank_candidates"]+=1
            if not all(old.possible(S,bits,q) for q in qs):continue
            any_unlinked=True;c["unlinked_candidates"]+=1
            failed=next((q for q in qs if not l.allowed_start_residues(x,S,bits,W,rows,q)),None)
            if failed is None:
                any_linked=True;c["linked_candidates"]+=1
            elif len(examples)<5:
                examples.append((x,S,F,failed))
        c["rank_starts"]+=any_rank;c["unlinked_starts"]+=any_unlinked;c["linked_starts"]+=any_linked
    print("Range",1,hi)
    for k in sorted(c):print(k,c[k])
    print("Examples passing all unlinked moduli and failing linkage",examples)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("--hi",type=int,default=100000)
    o=a.parse_args();scan(o.hi)
