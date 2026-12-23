"""Check every partner, of either size, for the starts from pell_transfer."""
from collections import Counter
from itertools import product
from math import gcd, prod
from multiprocessing import Pool
from verify_smaller import eliminate, kernel, local, matrices, span


def factor(n):
    p = 2
    while p*p <= n:
        if n%p == 0:
            e=0
            while n%p == 0:
                e+=1
                n//=p
            yield p,e
        p+=1 if p==2 else 2
    if n>1:
        yield n,1


def check(y):
    f = [list(factor(y+i)) for i in range(3)]
    S = [[p for p,e in row] for row in f]
    if min(map(len,S))<2:
        return 'singleton'
    D = [prod(p for p,e in row if e%2) for row in f]
    A=matrices(S)[0]
    masks=[]
    for i in range(3):
        ks=kernel(A[i],len(S[i]))
        masks.append([prod(p for j,p in enumerate(S[i]) if v>>j&1) for v in span(ks)])
    used=False
    for ds in product(*masks):
        if len(set(ds))<3:
            continue
        F=tuple(d*t//gcd(d,t)**2 for d,t in zip(D,ds))
        if not all(local(F,S,q) for q in (2,5,7,13,17)):
            continue
        used=True
        for limit in (1500,20000,100000):
            result=eliminate(S,F,limit)
            if result!='budget':
                break
        if result=='budget':
            return y
    return 'Pell' if used else 'local'


def certify(rows):
    if not __debug__:
        raise RuntimeError('Enable assertions')
    starts=sorted({y for _,_,_,y in rows})
    with Pool(5) as pool:
        counts=Counter(pool.map(check,starts))
    print('All partners',counts)
    assert set(counts)<={'Pell','singleton','local'}
    assert sum(counts.values())==len(starts)
