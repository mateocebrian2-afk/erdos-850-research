"""Run with python check_pairs.py. Uses only Python's integer arithmetic."""
from pairs import H0,pairs,candidates
from multiprocessing import Pool

def block(item):
    (p,g),prod=item
    n=0
    for B,xs,start,stop,R in candidates(p,g,prod):
        # If alpha = L/S >= 1, any possible denominator is at most D.
        D=1<<((R+2)//2)
        shift=H0-R-2
        n+=stop-start
        for A in xs[start:stop]:
            L,S = (A,B) if A>B else (B,A)
            prev,rem = S,L%S
            old,d = 0,1
            while rem:
                u,v=divmod(prev,rem)
                new=old+u*d
                if new>D:
                    break
                prev,rem=rem,v
                old,d=d,new
            if (rem<<shift)<=S:
                raise ArithmeticError((p,g,prod,A,B,R,d,rem))
    return len(g),n

def audit():
    # Independently enumerate every set of 3 to 5 possible high bases.
    # Test every permitted placement yielding two singles or 1+2+2.
    from pairs import primes,CAP
    from itertools import combinations
    from math import prod
    from collections import Counter
    tab=dict(pairs())
    seen=Counter()
    def visit(s,t,start):
        k=len(s)
        if k>=3:
            seen[k]+=1
            if k==3:
                assert tab[s[0],(s[1],)]<=t
            else:
                for p,q in combinations(s,2):
                    assert tab[p,(q,)]<=t
            if k==5:
                for p in s:
                    for g in combinations([q for q in s if q!=p],2):
                        if p*prod(g)**2<t:
                            assert tab[p,g]<=t
                return
        for j in range(start,len(primes)):
            p=primes[j]
            if t*p**max(1,3-k)>CAP:
                break
            visit(s+(p,),t*p,j+1)
    visit((),1,0)
    print("High-prime sets for k = 3, 4, 5:",*(seen[k] for k in (3,4,5)),flush=True)

if __name__=="__main__":
    audit()
    with Pool(5) as pool:
        out=pool.map(block,list(pairs()),chunksize=2)
    for k in (1,2):
        nums=[n for j,n in out if j==k]
        print("bases in second position",k,"support pairs",len(nums),
              "power pairs",sum(nums))
    print("All Euclidean tests passed.")
