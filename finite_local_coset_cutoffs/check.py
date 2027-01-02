"""Independent coset scan checks, finite-depth audits, and hard support application."""
import sys,importlib.util
from pathlib import Path
from math import gcd,isqrt
from collections import defaultdict
import random

root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("hard272",root/"eighth_power_fiber_closure"/"check.py")
hard=importlib.util.module_from_spec(spec);spec.loader.exec_module(hard)
lift=hard.lift

def C(d):return 2*(d-1)*(d*d-d-1)
def K(d):return 4*d*d-1
def safe(d,q):return q>K(d) and (q-K(d))**2>C(d)**2*q
def cutoff(d):
    lo,hi=K(d)+1,(C(d)+2*d+2)**2
    while lo<hi:
        m=(lo+hi)//2
        if safe(d,m):hi=m
        else:lo=m+1
    assert safe(d,lo) and not safe(d,lo-1)
    return lo

def pattern_count(q,d):
    e=(q-1)//d
    # Independent direct powers; no primitive root or SPF character recursion.
    seen=set()
    a,b=1,pow(2,e,q)
    for m in range(2,q-1):
        c=pow(m+1,e,q);seen.add((a,b,c))
        if len(seen)==d**3:return len(seen)
        a,b=b,c
    return len(seen)

def bad_file(path):
    raw=Path(path).read_text().splitlines();assert raw[0]=="d\tq\tpatterns"
    bad=defaultdict(dict)
    for line in raw[1:]:
        d,q,n=map(int,line.split())
        assert q not in bad[d] and q<cutoff(d) and (q-1)%d==0
        assert pattern_count(q,d)==n<d**3
        bad[d][q]=n
    summary={2:(4,17),3:(13,283),4:(38,1153),5:(48,3331),
             7:(84,8219),8:(155,15121)}
    for d,(n,m) in summary.items():
        assert len(bad[d])==n and max(bad[d])==m,(d,len(bad[d]),max(bad[d]))
    # Exhaustive independent scan for d<=5, deterministic good-prime
    # samples for d=7,8,9. The C++ scan checks all the large ranges.
    s=lift.spf(cutoff(9))
    rng=random.Random(409)
    for d in (2,3,4,5,7,8,9):
        primes=[q for q in range(5,cutoff(d)) if s[q]==q and (q-1)%d==0]
        if d<=5:
            direct={q:c for q in primes if (c:=pattern_count(q,d))<d**3}
            assert direct==bad[d],(d,direct,bad[d])
        else:
            good=[q for q in primes if q not in bad[d]]
            checks=good[:20]+good[-20:]+rng.sample(good,min(60,len(good)))
            assert all(pattern_count(q,d)==d**3 for q in checks)
        print("degree",d,"cutoff",cutoff(d),"bad",len(bad[d]),"max",max(bad[d]),flush=True)
    return bad

def depth(L,ell,k,q,S):
    b=1 if q!=ell else k+(2 if q==2 else 1)
    num=sum(q in s for s in S)
    if num==0:return b
    if num==1:return 2*b-1
    assert q==2 and num==2
    return 2*b

def joint(N,S,tr,L,q,s):
    bits=[lift.mask_bits(N,i-1,sorted(S[i]),tr[i],q,s,L) for i in range(3)]
    return bool(bits[0]&bits[1]&bits[2])

def audit_depth():
    rng=random.Random(850);count=0
    fac=lift.spf(1001)
    for N in (5,6,7,8,11,14,19,25,40,49,81,97):
        S=[lift.support(v,fac) for v in (N-1,N,N+1)]
        for ell,k in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1)):
            L=ell**k
            for q in (2,3,5,7,11,13):
                s=depth(L,ell,k,q,S)
                # Compare one further digit with direct local test, for
                # arbitrary masks (no rank restriction).
                if q**(s+1)>20000:continue
                for _ in range(3):
                    tr=tuple(tuple(rng.randrange(L) for _ in sorted(p)) for p in S)
                    a=joint(N,S,tr,L,q,s)
                    b=joint(N,S,tr,L,q,s+1)
                    assert a==b,(N,L,q,s,tr,a,b)
                    count+=1
    print("depth regression masks",count)

def hard_complete(bad):
    hard.verify_supports()
    p=None
    N=hard.N; S=[set(s) for s in hard.S];allp=set.union(*S)
    for k in (1,2):
        L=2**k;p=hard.run(k,p)
        # Exact set of potentially obstructing external primes, selecting
        # the proper character order gcd(L,q-1), not simply q=1 mod L.
        ext=sorted({q for d,entry in bad.items() if L%d==0
                    for q in entry if q not in allp and gcd(L,q-1)==d})
        for tr in p:
            # At q=2 the finite-depth theorem uses 2k+4 (N is odd).
            assert joint(N,S,tr,L,2,2*k+4)
            for q in allp-{2}:
                # Odd support: unit coset at base q and common residue N.
                d=gcd(L,q-1)
                for i,ps in enumerate(hard.S):
                    if q in ps:continue
                    w=1
                    for a,z in zip(ps,tr[i]):w=w*pow(a,z,q)%q
                    assert pow(w,(q-1)//d,q)==1
            for q in ext:
                assert joint(N,S,tr,L,q,1)
        print("COMPLETE LOCAL RELAXATION",L,"survivors",len(p),"external tested",len(ext),"max",max(ext,default=0),flush=True)
    assert len(p)==273

def main():
    bad=bad_file(sys.argv[1])
    audit_depth()
    hard_complete(bad)
    print("PASS")
if __name__=="__main__":
    main()
