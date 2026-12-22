"""Reproducible independent accounting and direct parity-subset cross-checks."""
from ast import literal_eval
from collections import Counter
from itertools import product
from math import gcd,isqrt,prod
import quartic_anchor_check as a

def read_enumeration(path):
    N,points=a.load_points(path)
    lines=open(path).read().splitlines();last=1;C=Counter();blocks=0
    for line in lines:
        if line.startswith("Block "):
            _,lo,hi,raw=line.split(" ",3);lo=int(lo);hi=int(hi)
            assert lo==last+1 and lo<=hi
            c=Counter(dict(literal_eval(raw)))
            assert c["b1_tests"]==2*c["squarefree_d"]
            assert c["b_gt1_pairs"]==sum(c[k] for k in ("no_rank","mod_nonsquare","exact_tests"))
            C.update(c);last=hi;blocks+=1
        elif line.startswith("Totals "):
            assert C==Counter(dict(literal_eval(line[7:])))
    assert last==N and C["solutions"]==len(points)
    for D,t,b in points:
        assert all(e==1 for p,e in a.factor(D))
        assert D%b==0
        assert t*(t+1)*(t+2)%D==0
        n=t*(t+1)*(t+2)//D
        assert isqrt(n)**2==n
        assert (t+1)%b==0 and isqrt((t+1)//b)**2==(t+1)//b
    assert len({t for D,t,b in points})==len(points)
    print(path,blocks,"blocks",len(points),"distinct starts",flush=True)
    return N,points,C

def independent_pairs(N):
    # Independent prime marking rather than SPF factor tuples.
    omega=bytearray(N+1);sq=bytearray(b'\x01')*(N+1)
    for p in range(2,N+1):
        if omega[p]:continue
        for n in range(p,N+1,p):omega[n]+=1
        p2=p*p
        if p2<=N:sq[p2::p2]=bytes(N//p2)
    dcount=sum(sq[2:])
    pairs=sum((1<<omega[n])-1 for n in range(2,N+1) if sq[n])-dcount
    return dcount,pairs

def direct_candidates(S,D):
    allowed=[]
    for i,sp in enumerate(S):
        qlist={q for j,s in enumerate(S) if i!=j for q in s if q!=2}
        W=[]
        for bits in product((0,1),repeat=len(sp)):
            w=prod(p for p,b in zip(sp,bits) if b)
            if all(pow(w%q,(q-1)//2,q)==1 for q in qlist):W.append(w)
        allowed.append(W)
    out=set()
    for W in product(*allowed):
        if len(set(W))!=3:continue
        F=tuple(x*w//gcd(x,w)**2 for x,w in zip(D,W))
        for q in (2,5,7,13,17):
            m=32 if q==2 else q
            R=[{f*k*k%m for k in range(m) if (f*k*k%q==0)==(q in s)} for f,s in zip(F,S)]
            if not any((r+1)%m in R[1] and (r+2)%m in R[2] for r in R[0]):break
        else:out.add(F)
    return out

if __name__=="__main__":
    assert __debug__
    _,p100,_=read_enumeration("quartic_100k.log")
    _,p1,_=read_enumeration("quartic_1m.log")
    N,p5,C=read_enumeration("quartic_5m.log")
    assert set(p100)=={r for r in p5 if r[0]<=100000}
    assert set(p1)=={r for r in p5 if r[0]<=1000000}
    assert independent_pairs(N)==(C["squarefree_d"],C["b_gt1_pairs"])
    print("Independent squarefree marking and divisor-pair count agree.",flush=True)
    n=F=nonzero=0
    for D,t,b in p5:
        S,G=a.support_data(t)
        if min(map(len,S))<2:continue
        expected=direct_candidates(S,G);actual=set(a.candidates(S,G))
        assert expected==actual
        n+=1;F+=len(actual);nonzero+=bool(actual)
    assert (n,F,nonzero)==(739,50,38)
    print("Direct subset enumeration:",n,"anchors,",F,"candidates at",nonzero,"anchors.",flush=True)
