from math import gcd
from functools import lru_cache
from search import primes
from strengthen import possible2
import strengthen,json,sys
@lru_cache(None)
def relations(M,S):
    if any(gcd(p,M)>1 for p in S):return None
    d=len(S); H={1:(0,)*d}; K=[]
    for i,p in enumerate(S):
        k=1; v=p%M
        while v not in H:k+=1;v=v*p%M
        rel=list(-z for z in H[v]);rel[i]+=k;K.append(tuple(rel))
        J={};v=1
        for e in range(k):
            for r,t in H.items():
                u=list(t);u[i]+=e;J[r*v%M]=tuple(u)
            v=v*p%M
        H=J
    return tuple(K)
@lru_cache(None)
def exact_group(M,S,q):
    K=relations(M,S)
    if K is None:return set()
    if q in S:return {0}
    H={1}
    for R in K:
        t=1
        for p,e in zip(S,R):t=t*pow(p,e,q)%q
        v=t; r={1}
        while v!=1:r.add(v);v=v*t%q
        H={a*b%q for a in H for b in r}
        if len(H)==q-1:break
    return H
strengthen.group=exact_group
if __name__=='__main__':
    Q=int(sys.argv[1]);qs=primes(Q)
    for l in open('strengthened.jsonl'):
        d=json.loads(l);M=d['M'];g=d['g'];s=[];c=d['certificates']
        for A,B,C in map(lambda ss:map(tuple,ss),d['survivors']):
            for q in sorted(set(A+B+C+tuple(qs)),key=lambda q:(q not in A+B+C,q)):
                if not possible2(g,M,A,B,C,q):
                    c.append([A,B,C,'kernel',q]);break
            else:s.append([A,B,C])
        print(json.dumps(dict(M=M,g=g,survivors=s,certificates=c)),flush=True)
