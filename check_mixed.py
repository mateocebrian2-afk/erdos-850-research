"""Replay numeric mixed_sieve.log rows without importing any project code."""
from itertools import product
from math import isqrt,prod
from pathlib import Path


def factors(n):
    out=[]
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
    if n>1:out.append(n)
    return out


def replay(x,F,E,Q):
    S=[factors(x+i) for i in range(3)]
    assert E>0 and E%2==0
    assert all(q>2 and factors(q)==[q] and all(q not in sp for sp in S) for q in Q)
    # For each modulus directly tabulate E-th powers of units.
    primes=set(Q).union(*S)-{2}
    powers={q:{pow(a,E,q) for a in range(1,q)} for q in primes}
    coords=[]
    for i,sp in enumerate(S):
        assert prod(p for p in sp if F[i]%p==0)==F[i]
        options=[]
        for exps in product(*(range(int(F[i]%p==0),E,2) for p in sp)):
            z=prod(p**a for p,a in zip(sp,exps))
            if any((i-j)*pow(z,-1,q)%q not in powers[q]
                   for j in range(3) if j!=i for q in S[j] if q!=2):
                continue
            options.append(tuple({(z*t-i)%q for t in powers[q]} for q in Q))
        coords.append(options)
    for a,b,c in product(*coords):
        if all(u & w & t for u,w,t in zip(a,b,c)):
            return False
    return True


if __name__=='__main__':
    rows=set()
    for line in Path('mixed_sieve.log').read_text().splitlines():
        if line.startswith('summary'):continue
        x,a,b,c,E,*Q=map(int,line.split())
        key=(x,a,b,c)
        assert key not in rows and replay(x,(a,b,c),E,Q),line
        rows.add(key)
    assert len(rows)==213 and len({key[0] for key in rows})==186
    print('Replayed 213 distinct certificates for 186 starts.')
    for x in range(1,201):
        F=[]
        for n in range(x,x+3):
            f=n
            for p in factors(n):
                while f%(p*p)==0:f//=p*p
            F.append(f)
        Q=[q for q in (5,7,13,17) if all((x+i)%q for i in range(3))]
        assert not replay(x,F,4,Q)
    print('Retained 200 realized triples.')
