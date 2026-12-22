"""Reconstruct every remaining possible odd gap-two match using valuations."""
from collections import Counter
import sys
from math import prod,isqrt,lcm
from multiprocessing import get_context
import verify_smaller as v

def strip(z,S):
    assert z>0
    for p in S:
        while z%p==0:z//=p
    return z

def test(row):
    x,F,G,R=row
    D=F*G
    P=v.support(x,spf)
    Q=v.support(x+2,spf)
    assert prod(P)*prod(Q)==R and R%D==0 and set(P).isdisjoint(Q)
    A,B=v.fundamental(D,10**9)
    assert A%2==0 and strip(A-1,P)==strip(A+1,Q)==1
    n=lcm(*(v.rank_p(A,B,D,p) for p in P+Q if D%p))
    if n%2==0:return 'even_index'
    T=1
    for p in P+Q:
        m=p
        while v.unit_power(A,B,D,n,m)[1]==0:
            T*=p
            m*=p
    H=1+D*T*T
    X=isqrt(H)
    if X*X!=H:return 'nonsquare'
    if X-1<=x:return 'too_small'
    if (X-1)%prod(P) or (X+1)%prod(Q):return 'wrong_split'
    assert strip(X-1,P)==strip(X+1,Q)==1
    raise AssertionError(('CHECK GAP TWO',x,X-1))

if __name__=="__main__":
    N=int(sys.argv[1])
    spf=v.sieve(N+2)
    rows=[]
    for line in sys.stdin:
        row=tuple(map(int,line.split()))
        if row[0]==0:break
        rows.append(row)
    assert row[0]==0 and row[1]==N and row[3]==len(rows)
    with get_context('fork').Pool(int(sys.argv[2])) as pool:
        counts=Counter(pool.imap(test,rows,128))
    assert sum(counts.values())==len(rows)
    print('Original candidates',row[2],'remaining',len(rows),sorted(counts.items()))
    print('No odd gap-two pair with x <=',N,'and unrestricted y > x.')
