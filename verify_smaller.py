"""Verify the smaller-start exclusion for Erdos problem 850.
Use CPython 3.10+ on Linux without -O. No third-party dependencies.
Run python3 verify_smaller.py 10000000 7
"""
import sys
import multiprocessing as mp
from array import array
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd,isqrt,lcm,prod

if not __debug__: raise RuntimeError("Run without -O")

def sieve(n):
    smallest = array('I',range(n+1))
    for p in range(2, isqrt(n)+1):
        if smallest[p] == p:
            for j in range(p*p,n+1,p):
                if smallest[j] == j:
                    smallest[j] = p
    return smallest

def support(n, spf):
    arr=[]
    while n>1:
        p=spf[n]
        arr.append(p)
        while n%p==0:
            n//=p
    return tuple(arr)

def sf(n, spf):
    arr=[]
    while n>1:
        p=spf[n]
        e=0
        while n%p==0:
            n//=p
            e^=1
        if e:
            arr.append(p)
    return tuple(arr)

def chi(a,q):
    # Legendre sign encoded as 0 or 1
    v=pow(a%q,(q-1)//2,q)
    assert v in (1,q-1), (a,q)
    return int(v!=1)

def kernel(rows,n):
    # reduced triangular pivot system; one vector for each free variable
    piv={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i in piv: v^=piv[i]
            else: piv[i]=v;break
    out=[]
    for f in range(n):
        if f in piv: continue
        v=1<<f
        for i in sorted(piv):
            if (v&piv[i]).bit_count()%2: v^=1<<i
        assert all((v&r).bit_count()%2==0 for r in rows)
        out.append(v)
    return out

def matrices(S):
    A={}
    b={}
    for i in range(3):
        A[i]=[]
        b[i]=[]
        for j in range(3):
            if j==i: continue
            for q in S[j]:
                if q==2: continue
                A[i].append(sum(chi(p,q)<<a for a,p in enumerate(S[i])))
                b[i].append(chi(i-j,q))
    return A,b

def span(B):
    out=[0]
    for b in B: out += [v^b for v in out]
    return out

def local_squares(d,q,M,hasq):
    # d*t^2 modulo M, with correct divisibility by q (mod M).
    return {d*t*t%M for t in range(M) if bool(d*t*t%q==0)==hasq}

@lru_cache(None)
def residues(d,q,hasq):
    m=32 if q==2 else q
    return tuple(sorted(local_squares(d,q,m,hasq)))
def local(F,S,q):
    m=32 if q==2 else q
    a,b,c=(residues(d%m,q,q in s) for d,s in zip(F,S))
    return any((r+1)%m in b and (r+2)%m in c for r in a)
def candidates(x,S,spf):
    A=matrices(S)[0];ks=[kernel(A[i],len(S[i])) for i in range(3)]
    if sum(bool(ks[i]) for i in range(3))<2:return
    D=tuple(prod(sf(x+i,spf)) for i in range(3))
    vals=[[prod(p for j,p in enumerate(S[i]) if v>>j&1) for v in span(ks[i])] for i in range(3)]
    for a,b,c in product(*vals):
        if a==b or a==c or b==c:continue
        F=tuple(d*w//gcd(d,w)**2 for d,w in zip(D,(a,b,c)))
        if all(local(F,S,q) for q in (2,5,7,13,17)):yield F
@lru_cache(maxsize=4096)
def fundamental(d,limit):
    """Return fundamental positive (X,Y) or None if step budget exhausted."""
    a0=isqrt(d)
    if a0*a0==d:return None
    m=0;q=1;a=a0
    p0,p1=0,1
    r0,r1=1,0
    for step in range(1,limit+1):
        p0,p1=p1,a*p1+p0
        r0,r1=r1,a*r1+r0
        m=q*a-m
        q=(d-m*m)//q
        a=(a0+m)//q
        if q==1 and step%2==0:
            assert p1*p1-d*r1*r1==1
            return p1,r1
    return None

def distinct_factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p+=1 if p==2 else 2
    if n>1:yield n

def mul(a,b,D,M=None):
    x,y=a;u,v=b
    w,z=x*u+D*y*v,x*v+y*u
    return (w,z) if M is None else (w%M,z%M)

def unit_power(A,B,D,k,M=None):
    u=(1,0);v=(A,B) if M is None else (A%M,B%M)
    while k:
        if k&1:u=mul(u,v,D,M)
        k>>=1
        if k:v=mul(v,v,D,M)
    return u

def rank_p(A,B,D,p):
    assert D%p!=0
    if p==2:
        return 1 if B%2==0 else 2
    g=mul((A%p,B%p),(A%p,B%p),D,p)
    k=p-(1 if pow(D%p,(p-1)//2,p)==1 else -1)
    assert unit_power(*g,D,k,p)==(1,0)
    for ell in distinct_factors(k):
        while k%ell==0 and unit_power(*g,D,k//ell,p)==(1,0):k//=ell
    assert unit_power(A,B,D,k,p)[1]==0
    return k

def strip_smooth(n,S):
    for p in S:
        while n%p==0:n//=p
    return n==1

def eliminate(S,F,limit):
    data=[]
    for i,j in combinations(range(3),2):
        R=prod(set(S[i]+S[j]))
        D=F[i]*F[j]//gcd(F[i],F[j])**2
        if D==1:return 'square_pair'
        data.append((D,R,i,j))
    # test cheapest squarefree radicand first
    for D,R,i,j in sorted(data):
        f=fundamental(D,limit)
        if f is None:continue
        A,B=f
        # B divides all Pell Y-coordinates for squarefree D.
        # Every prime of B must belong to R for a candidate with that support.
        P=tuple(sorted(set(S[i]+S[j])))
        if not strip_smooth(B,P):return 'fundamental_outside_prime'
        k=1
        for p in P:
            if D%p!=0:
                k=lcm(k,rank_p(A,B,D,p))
        # smallest rank k with (R/D)|B_k, so corresponding X is fundamental for d=D*(R/D)^2.
        # Cheap modular screen, every support prime must occur in the corresponding coordinate.
        Q=tuple(sorted(set().union(*S, (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47))))
        M=2*prod(Q)
        X,Y=unit_power(A,B,D,k,M)
        if j-i==1:
            if X%2==0:return 'rank_mod_excluded'
            x=(X-1)//2-i
        else:x=X-1
        # modulus after dividing by 2 is still a multiple of all Q.
        for h in range(3):
            if any(((x+h)%p==0)!=(p in S[h]) for p in Q):
                return 'rank_mod_excluded'

        # If the modular test passes, try another coordinate pair.
    return 'budget'

def scan(arg):
    lo,hi=arg
    counts=Counter()
    left=[]
    S=[support(lo,spf),support(lo+1,spf)]
    for x in range(lo,hi+1):
        S=S[-2:]+[support(x+2,spf)]
        if min(map(len,S))<2:
            counts['single']+=1
            continue
        any_left=any_pell=False
        for F in candidates(x,S,spf):
            any_pell=True
            for limit in (1500,12000,100000,500000):
                t=eliminate(S,F,limit)
                if t!='budget':break
            counts['tuple_'+t]+=1
            if t=='budget':
                any_left=True
                left.append((x,S,F))
        counts['open' if any_left else 'Pell' if any_pell else 'local']+=1
    assert sum(counts[k] for k in ('single','open','local','Pell'))==hi-lo+1
    return lo,hi,counts,left

if __name__=='__main__':
    N,workers=map(int,sys.argv[1:3])
    assert 1<=N<=10000000 and workers>0
    spf=sieve(N+2)
    tasks=[(x,min(x+99999,N)) for x in range(1,N+1,100000)]
    totals=Counter()
    last=0
    with mp.get_context('fork').Pool(workers) as pool:
        for lo,hi,counts,left in pool.imap(scan,tasks):
            assert lo==last+1
            last=hi
            totals.update(counts)
            print(lo,hi,sorted(counts.items()),flush=True)
            for v in left:print('UNRESOLVED',v,flush=True)
    print('Totals',sorted(totals.items()))
    assert last==N and totals['open']==0
    print('Verified all starts 1 through',N,'with no upper bound on the partner.')
