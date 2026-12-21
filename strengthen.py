import json
from math import gcd
from functools import lru_cache
from search import primes
from partition import possible
from valuation import viable_witness
@lru_cache(None)
def order(p,M):
    if gcd(p,M)>1:return None
    t=p%M;r=1
    while t!=1:t=t*p%M;r+=1
    return r
@lru_cache(None)
def group(M,S,q):
    # product of powers congruent 1 mod M; for q dividing support require residue 0.
    if any(gcd(p,M)>1 for p in S):return set()
    if q in S:return {0}
    if len(S)==1:
        p=S[0]
        a=pow(p,order(p,M),q)
        R={1};v=a
        while v!=1:R.add(v);v=v*a%q
        return R
    # General: exact direct product subgroup, but may be expensive. Overapproximation via modulo gcd(q-1, etc) not needed.
    from search import subgroup
    return subgroup(S,q)
def possible2(g,M,A,B,C,q):
    U,V,W=[group(M,S,q) for S in (A,B,C)]
    if not U or not V or not W:return False
    if q==2:
        for m in range(4):
            if (m+g)%2!=1:continue
            c0=1+M*(m*(m+1)//g);c1=1+M*((m*m-1)//g);c2=1+M*(m*(m-1)//g)
            if c0%2 in U and c1%2 in V and c2%2 in W and (c0%2 or (m-1)%2==0) and (c1%2 or m%2==0) and (c2%2 or (m+1)%2==0):return True
        return False
    a=M*pow(g,-1,q)%q
    if q in A: ms=[1]
    elif q in B: ms=[0]
    elif q in C: ms=[q-1]
    else:ms=range(q)
    return any((1+a*m*(m+1))%q in U and (1+a*(m*m-1))%q in V and (1+a*m*(m-1))%q in W for m in ms)
def main(Q):
    qs=primes(Q)
    for l in open('valuation.jsonl'):
        d=json.loads(l);M=d['M'];g=d['g'];s=[];c=d['certificates']
        for A,B,C in map(lambda ss:map(tuple,ss),d['survivors']):
            for q in sorted(set(A+B+C+tuple(qs)),key=lambda q:(q not in A+B+C,q)):
                if not possible2(g,M,A,B,C,q):
                    c.append([A,B,C,'order',q]);break
            else:s.append([A,B,C])
        print(json.dumps(dict(M=M,g=g,survivors=s,certificates=c)),flush=True)
if __name__=='__main__':
    import sys
    main(int(sys.argv[1]))
