from kernel import exact_group
from search import primes
from math import gcd
from itertools import combinations
import json
def test(M,g,pat,Q):
    if gcd(g,Q)>1 or any(gcd(p,Q)>1 for S in pat for p in S):return False
    R=[exact_group(M,tuple(S),Q) for S in pat]
    a=M*pow(g,-1,Q)%Q
    return not any((1+a*m*(m+1))%Q in R[0] and (1+a*(m*m-1))%Q in R[1] and (1+a*m*(m-1))%Q in R[2] for m in range(Q))
if __name__=='__main__':
    ds=[json.loads(l) for l in open('certificates.jsonl')]
    for d in ds:
        if not d['survivors']:continue
        M,g=d['M'],d['g'];s=[]
        for pat in d['survivors']:
            ps=[q for q in primes(113) if q>2 and all(q not in S for S in pat)]
            cand=sorted(set([q*q for q in ps]+[q**3 for q in ps if q**3<200000]+[q*r for q,r in combinations(ps,2)]+[q*r*t for q,r,t in combinations(ps,3) if q*r*t<50000]))
            for Q in cand:
                if test(M,g,pat,Q):
                    print(M,g,pat,'excluded by',Q,flush=True);d['certificates'].append(pat+['composite',Q]);break
            else:
                print(M,g,pat,'survives',flush=True);s.append(pat)
        d['survivors']=s
    with open('expanded.jsonl','w') as f:
        for d in ds:f.write(json.dumps(d,separators=(',',':'))+'\n')
