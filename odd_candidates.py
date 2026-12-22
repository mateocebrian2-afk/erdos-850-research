"""Generate necessary square classes for odd gap-two collisions. CPython 3.10+ Linux."""
from math import gcd,prod
from sys import argv
from multiprocessing import get_context
from functools import lru_cache
import verify_smaller as v

def options(A,B):
    rows=[sum(v.chi(p,q)<<i for i,p in enumerate(A)) for q in B]
    for mask in v.span(v.kernel(rows,len(A))):
        w=prod(p for i,p in enumerate(A) if mask>>i&1)
        if w%8==1:yield w

def xor(a,b):
    return a*b//gcd(a,b)**2

@lru_cache(None)
def possible(r,s,q):
    # Offset 0 is zero modulo q iff r is zero here or q divides x.
    return any(t and (t+2)%q and pow(t*r,(q-1)//2,q)==1 and
               pow((t+2)*s,(q-1)//2,q)==1 for t in range(q))

def generate(x,spf):
    A=v.support(x,spf);B=v.support(x+2,spf)
    a=list(options(A,B));b=list(options(B,A))
    if len(a)+len(b)==2:return
    f=prod(v.sf(x,spf));g=prod(v.sf(x+2,spf))
    for w in a:
        for z in b:
            if w==z:continue
            F=xor(f,w);G=xor(g,z)
            if all(x*(x+2)%q==0 or possible(F%q,G%q,q) for q in (3,5,7,11,13,17,19)):
                yield x,F,G,prod(A)*prod(B)

def block(interval):
    lo,hi=interval
    return ''.join('%d %d %d %d\n'%t for x in range(lo,hi,2) for t in generate(x,spf))

if __name__=="__main__":
    N=int(argv[1]);assert 3<=N<=10000000 and N%2==0
    spf=v.sieve(N+2)
    tasks=[(x,min(N+1,x+10000)) for x in range(3,N+1,10000)]
    with get_context('fork').Pool(int(argv[2])) as pool:
        for batch in pool.imap(block,tasks):
            print(batch,end='')
    print('0',N,0,0)
