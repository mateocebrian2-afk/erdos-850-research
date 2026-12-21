from search import factor,primes,subgroup
from itertools import product,combinations
import sys
def splits(T):
    for a in product(range(3),repeat=len(T)):
        A=tuple(p for p,b in zip(T,a) if b==1)
        C=tuple(p for p,b in zip(T,a) if b==2)
        if A and C:yield A,C
def subsets(S):
    for a in range(1,len(S)+1):
        yield from combinations(S,a)
def groups(S,q):
    return {0} if q in S else subgroup(S,q)
def possible(g,M,A,B,C,q):
    U,V,W=[groups(S,q) for S in (A,B,C)]
    if q==2:
        for m in range(4):
            if (m+g)%2!=1:continue # g=1 -> m even; g=2 -> m odd
            c0=1+M*(m*(m+1)//g)
            c1=1+M*((m*m-1)//g)
            c2=1+M*(m*(m-1)//g)
            if c0%2 in U and c1%2 in V and c2%2 in W and (c0%2 or (m-1)%2==0) and (c1%2 or m%2==0) and (c2%2 or (m+1)%2==0):return True
        return False
    a=M*pow(g,-1,q)%q
    if q in A: ms=[1]
    elif q in B: ms=[0]
    elif q in C: ms=[q-1]
    else:ms=range(q)
    return any((1+a*m*(m+1))%q in U and (1+a*(m*m-1))%q in V and (1+a*m*(m-1))%q in W for m in ms)
def patterns(g,M):
    D=factor(M-g); T=factor(g+2*M)
    for B in subsets(tuple(D)):
        if not any(D[p]%2==0 and (g==1 or p!=2) for p in B):continue
        for A,C in splits(tuple(p for p in T if p not in B)):
            yield A,B,C
def test(g,M,qs):
    survivors=[];cert=[]
    for A,B,C in patterns(g,M):
        for q in sorted(set(A+B+C+tuple(qs)),key=lambda q:(q not in A+B+C,q)):
            if not possible(g,M,A,B,C,q):
                cert.append([A,B,C,q]);break
        else:survivors.append([A,B,C])
    return survivors,cert
if __name__=='__main__':
    lo,hi,Q=map(int,sys.argv[1:])
    qs=primes(Q)
    import json
    for M in range(lo,hi+1):
        for g in (1,2):
            s,c=test(g,M,qs)
            print(json.dumps(dict(M=M,g=g,survivors=s,certificates=c)),flush=True)
