"""Independent exact breadth-first verifier. NumPy int64 products stay below 10^10.
Checks the raw Stage 44 local predicate, with no older filters or node cap.
"""
import csv, math, sys
from functools import lru_cache
from pathlib import Path
import numpy as np
PLAN=[(8,[5]),(2,[17]),(3,[7,13]),(7,[29,43,113,337]),(3,[19,37,73,127,1009]),(5,[11,31,41,61,71,181,211,241,281,421,631,2521]),(3,[109,271,379,433,541,757,2161,7561,15121]),(2,[97,673,2017,3361,30241]),(2,[193,449,577,8641,12097,20161]),(11,[23,67,89,199,331,353,397,463,617,661,881,991,1321,2113,2311,2377,2971,3169,3697,4159,4621,5281,6337,7393,8317,9241,16633,18481,19009,23761])]

def check(R,S,u):
    pairs={(0,0)}; m=1; counts=[]
    for k,primes in PLAN:
        n=m*k
        pairs={(j+i*m,e+z*m) for j,e in pairs for i in range(k) for z in range(k)
               if math.gcd(j+i*m,math.gcd(n,R*S))==1 and (e+z*m)%math.gcd(n,8)==0 and math.gcd(e+z*m,math.gcd(n,u))==1}
        for l in primes:
            if not pairs: break
            assert all(l%d for d in range(2,math.isqrt(l)+1)) and n%(l-1)==0
            # Distinct tuples in the exponent group; powers computed with Python integer pow.
            Y=np.array([pow(x,R,l) for x in range(l)],dtype=np.int64)
            X=np.array([pow(x,S,l) for x in range(1,l-1)],dtype=np.int64)
            W=np.array([pow(x+1,u,l) for x in range(1,l-1)],dtype=np.int64)
            @lru_cache(None)
            def local(j,e):
                y=(pow(3,e,l)*W-1)%l
                return bool(np.any((y!=0)&(Y[y]==pow(2,j,l)*X%l)))
            pairs={(j,e) for j,e in pairs if local(j%(l-1),e%(l-1))}
        counts.append(len(pairs));m=n
        if not pairs: return counts
    return counts

if __name__=='__main__':
    path=Path(__file__).parent
    print('u,A,z,R,S,survivors_by_level',flush=True)
    for u in (5,7):
        rows=list(csv.DictReader(open(path/f'results{u}.csv')))
        for row in rows:
            R,S,A,z=map(int,(row['R'],row['S'],row['A'],row['z']))
            assert row['result']=='EXCLUDED'
            counts=check(R,S,u)
            print(f'{u},{A},{z},{R},{S},"{counts}"',flush=True)
            assert counts[-1]==0
