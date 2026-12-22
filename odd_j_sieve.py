from itertools import product,combinations
from math import prod,isqrt
from functools import lru_cache
import verify_smaller as v

def subsets(L):
    for k in range(1,len(L)+1):
        yield from combinations(L,k)

@lru_cache(None)
def subgroup(S,m,k):
    seen={1}
    for p in S:
        base=tuple(seen)
        u=pow(p,k,m)
        t=u
        while t not in seen:
            seen.update(a*t%m for a in base)
            t=t*u%m
    return seen

def valid(S,T,j,k):
    m=2*j
    checks=[(m,j+1)]+[(p,1) for p in T]
    tests=[]
    for mod,b in checks:
        h=subgroup(S,mod,k)
        tests.append((mod,{b*t%mod for t in h}))
    for vec in product(range(k),repeat=len(S)):
        g=prod(p**e for p,e in zip(S,vec))
        if all(g%m in H for m,H in tests):
            yield g

def kill(A,B,j,k,primes):
    C=set(valid(A,B,j,k))
    if not C:return True
    D=set(valid(B,A,j,k))
    if not D:return True
    if len(C)*len(D)>200000:return False
    pairs=set(product(C,D))
    for q in primes:
        if q in A+B or 2*j%q==0:continue
        L=subgroup(A,q,k);M=subgroup(B,q,k)
        if len(L)*len(M)>5000:continue
        if len(L)==len(M)==q-1:continue
        def reps(H):
            r={}
            for i in range(1,q):
                if i not in r:
                    for h in H:r[i*h%q]=i
            return r
        l=reps(L);m=reps(M)
        ok={(l[i],m[(i-2*j)%q]) for i in range(1,q) if (i-2*j)%q}
        if len(ok)==(q-1)**2//(len(L)*len(M)):continue
        pairs={(c,d) for c,d in pairs if (l[c%q],m[d%q]) in ok}
        if not pairs:return True
    return False

def run(N):
    spf=v.sieve(max(2000,2*N+1))
    primes=[q for q in range(3,2000,2) if spf[q]==q]
    larger=[q for q in range(3,12000,2) if all(q%p for p in range(2,isqrt(q)+1))]
    left=[]; tested=0
    for j in range(8,N+1,8):
        U=v.support(2*j+1,spf)
        V=v.support(2*j-1,spf)
        if min(len(U),len(V))<2:continue
        for A,B in product(subsets(U),subsets(V)):
            tested+=1
            if not any(kill(A,B,j,k,primes) for k in (4,6,8,12,16,24,32,36,48) if k**max(len(A),len(B))<=500000):
                if j==1024 and kill(A,B,j,256,larger):continue
                if j==4864 and kill(A,B,j,64,primes):continue
                left.append((j,A,B))
                print('open',j,A,B,flush=True)
    print("subset pairs",tested,"open",len(left),"through j =",N)
    assert not left
if __name__=='__main__':run(5000)
