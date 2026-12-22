"""Compare the odd-order test with other congruence filters before Pell."""
from collections import Counter
from math import prod
from mixed_controls import brute

import mixed_characters as odd
import multi_linked as linked
import support_residue_sieve as fixed
import verify_smaller as v


def compare(lo,hi):
    spf = v.sieve(hi+2)
    c = Counter()
    witnesses = {}
    for x in range(lo,hi+1):
        S = tuple(v.support(x+i,spf) for i in range(3))
        if min(map(len,S)) < 2:
            continue
        c["eligible_starts"] += 1
        survivors = set()
        for F in v.candidates(x,S,spf):
            c["baseline"] += 1
            if fixed.first_failure(S,F):
                continue
            c["fixed"] += 1
            survivors.add("fixed")
            reason,rows,choices = linked.prepare(x,S,F,spf)
            if reason:
                continue
            result = linked.search(rows,choices)[0]
            c["linked_"+result] += 1
            if result == "inconsistent":
                continue
            survivors.add("linked")
            print("Audit",x,S,F,flush=True)
            for ell in (3,5):
                status,qs = odd.screen(S,F,ell)
                c[str(ell)+"_"+status] += 1
                assert status != "budget" and brute(S,F,ell,odd.EXTERNAL) == (status == "possible")
                if odd.rejected(status):
                    witnesses.setdefault((ell,status),(x,F,qs))
                    break
                survivors.add(str(ell))
            else:
                c["remain"] += 1
        for stage in survivors:
            c[stage+"_starts"] += 1
    print("Starts",lo,hi,"without quartic or middle/Pell cutoffs")
    print("Counts",sorted(c.items()),"remaining",c["remain"])
    for stage in sorted(witnesses):
        print("First",stage,witnesses[stage])
    assert c["linked_possible"]+c["linked_budget"] == sum(c[k] for k in c
        if k.startswith("3_") and not k.endswith("starts"))
    assert c["3_possible"]+c["3_budget"] == sum(c[k] for k in c
        if k.startswith("5_") and not k.endswith("starts"))
    assert c["5_possible"]+c["5_budget"] == c["remain"]


if __name__ == "__main__":
    assert __debug__
    compare(20000001,20100000)
    compare(21821191,21821191)
