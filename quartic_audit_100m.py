"""Audit of quartic_100m.log (C++ prefilter bennett_enum.cpp + exact bennett_finish.py).

Checks:
  * every Point directly (D squarefree, t(t+1)(t+2)/D square, (t+1)/b square);
  * the audited Python list quartic_20m.log is exactly the D<=20M part;
  * the C++ count of squarefree d>1 equals the Moebius count sum mu(k) floor(N/k^2) - 1;
  * direct parity-subset enumeration agrees with quartic_anchor_check.candidates
    at every multi-prime anchor.
"""
import sys
from math import isqrt
import quartic_anchor_check as a
import quartic_audit as q

def squarefree_count(N):
    r=isqrt(N);mu=[1]*(r+1);isp=[True]*(r+1)
    for p in range(2,r+1):
        if isp[p]:
            for j in range(p,r+1,p):
                if j>p:isp[j]=False
                mu[j]=-mu[j]
            for j in range(p*p,r+1,p*p):mu[j]=0
    return sum(mu[k]*(N//(k*k)) for k in range(1,r+1))

def read(path):
    N,points=a.load_points(path)
    tot=[l for l in open(path) if l.startswith("TOTALS")]
    assert len(tot)==1
    C=dict(w.split("=") for w in tot[0].split()[1:])
    assert int(C["N"])==N and int(C["dlo"])==2 and int(C["dhi"])==N
    for D,t,b in points:
        assert all(e==1 for p,e in a.factor(D)) and D%b==0
        n,r=divmod(t*(t+1)*(t+2),D)
        assert r==0 and isqrt(n)**2==n
        assert (t+1)%b==0 and isqrt((t+1)//b)**2==(t+1)//b
    assert len({t for D,t,b in points})==len(points)
    return N,points,C

if __name__=="__main__":
    assert __debug__
    path=sys.argv[1] if len(sys.argv)>1 else "quartic_100m.log"
    N,P,C=read(path)
    print(path,len(P),"points checked directly",flush=True)
    N20,p20,_=q.read_enumeration("quartic_20m.log")
    assert N20==20000000 and set(p20)=={r for r in P if r[0]<=N20}
    print("quartic_20m.log equals the D<=20M subset.",flush=True)
    assert int(C["squarefree_d"])==squarefree_count(N)-1
    assert int(C["b1_tests"])==2*int(C["squarefree_d"])
    print("Moebius count of squarefree d>1 agrees:",C["squarefree_d"],flush=True)
    n=F=nonzero=0
    for D,t,b in P:
        S,G=a.support_data(t)
        if min(map(len,S))<2:continue
        expected=q.direct_candidates(S,G);actual=set(a.candidates(S,G))
        assert expected==actual
        n+=1;F+=len(actual);nonzero+=bool(actual)
    print("Direct subset enumeration:",n,"anchors,",F,"candidates at",nonzero,"anchors.",flush=True)
