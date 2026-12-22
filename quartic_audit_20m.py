"""Independent audit of quartic_20m.log, reusing quartic_audit.py checks.

Checks block accounting and every point directly, the divisor-pair count by
independent prime marking, that quartic_5m.log is exactly the D<=5M subset,
and the direct parity-subset enumeration for every anchor.
"""
import quartic_anchor_check as a
import quartic_audit as q

if __name__=="__main__":
    assert __debug__
    N5,p5,_=q.read_enumeration("quartic_5m.log")
    N,p20,C=q.read_enumeration("quartic_20m.log")
    assert N5==5000000 and N==20000000
    assert set(p5)=={r for r in p20 if r[0]<=N5}
    print("quartic_5m.log equals the D<=5M subset of quartic_20m.log.",flush=True)
    assert q.independent_pairs(N)==(C["squarefree_d"],C["b_gt1_pairs"])
    print("Independent squarefree marking and divisor-pair count agree.",flush=True)
    n=F=nonzero=0
    for D,t,b in p20:
        S,G=a.support_data(t)
        if min(map(len,S))<2:continue
        expected=q.direct_candidates(S,G);actual=set(a.candidates(S,G))
        assert expected==actual
        n+=1;F+=len(actual);nonzero+=bool(actual)
    print("Direct subset enumeration:",n,"anchors,",F,"candidates at",nonzero,"anchors.",flush=True)
