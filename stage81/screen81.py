"""Exact scalar verification of the argument in TRANSLATE81.md."""
import sys
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, ceil
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"stage80"))
from screen80 import cap, log_loss, log_up, log_unit

def ceiling(u,v):
    if u==3:
        return {31:716,100:789,1000:856}[v]
    return cap(u,v)

@lru_cache(None)
def log_integer(q):
    return log_up(q)

def certificate(b,u,k,ep,v,wmax,dmax,n):
    # ep bounds bu/d. Columns beyond height H are empty.
    lam=min(Q(b*u*k,wmax),Q(6))
    s=2*k%u
    H=(Q(u,n)+ep)/(2*lam)+Q(n-1,2*u)
    if H>=1:
        return None
    K=2*lam*H+Q((n-1)*s,u)*ep
    x=K-1
    assert x>0
    P=max(Q('34.5'),Q('1.098')*v)
    # First try the direct mass. A power of two suffices here.
    logK=ceil(K*dmax/b).bit_length()*Q('.694')
    simple=H+(Q('.694')+x*logK)/(b*P)
    if simple<1:
        return simple
    # Retaining the smallest nodes leaves at most two gaps per residue.
    loss=1+log_integer(ceil(2*u*K/x))+log_loss(u)
    refined=H+(Q('.694')+x*loss)/(b*P)
    if refined<1:
        return refined
    return None

def ranges(b,u):
    for v in (1000,100,31):
        yield v,Q(1,10000),ceiling(u,v),690000000000000
    for a in range(14):
        dmax=min(10000,2**(a+1))*b*u
        wmax=400 if dmax<=17000000 else 784
        for threshold,cut in [(69696,264),(5544,168),(2880,144)]:
            if dmax<=threshold:
                wmax=cut
        yield 0,Q(1,2**a),wmax,dmax

def test(b,u,k):
    assert gcd(2*k,u)==1
    worst=(Q(0),0)
    for v,ep,wmax,dmax in ranges(b,u):
        if 2*b*k>=wmax:
            continue
        result=certificate(b,u,k,ep,v,wmax,dmax,u)
        if result is None and not v:
            for n in range(u-1,0,-1):
                result=certificate(b,u,k,ep,v,wmax,dmax,n)
                if result is not None:
                    break
        if result is None:
            return False,v
        worst=max(worst,(result,v))
    return True,worst

def audit():
    assert log_up(2)<Q('.694')
    assert log_unit(Q(3,2))[0]+log_unit(Q(2))[0]>Q('1.098')
    outer=[(b,u) for u in range(3,1140,2) for b in range(6,325,6) if b*u<=6834]
    assert len(outer)==2554
    pairs=[]
    triples=[]
    count=0
    worst=(Q(0),0,0,0,0)
    failures=Counter()
    for b,u in outer:
        # The signed square root in stage 80 is available to every pair.
        excluded,val=test(b,u,1)
        if excluded:
            worst=max(worst,(*val,b,u,1))
            continue
        pairs.append((b,u))
        for k in range(1,(ceiling(u,1000)-1)//(2*b)+1):
            if gcd(k,u)!=1:
                continue
            count+=1
            if u==3 and b*k>210:
                continue
            excluded,val=test(b,u,k)
            if excluded:
                worst=max(worst,(*val,b,u,k))
            else:
                triples.append((b,u,k))
                failures[val]+=1
    # Check the arithmetic description of the lists in Candidates81.lean.
    limits=[(3,35),(5,25),(7,20),(9,16),(11,14),(13,12),(15,10),(17,9),
            (19,8),(23,7),(27,6),(33,5),(43,4),(57,3),(91,2),(183,1)]
    holes={(12,7,10),(12,11,7),(12,13,6),(12,43,2),(12,91,1),(18,13,4),
           (24,7,5),(24,13,3),(24,43,1),(30,7,4),(36,13,2),(42,11,2),
           (60,7,2),(72,13,1),(84,11,1),(120,7,1)}
    grid=[]
    for u in range(3,184,2):
        top=next(v for upper,v in limits if u<=upper)
        for i in range(1,top+1):
            for k in range(1,top//i+1):
                if gcd(k,u)==1 and (6*i,u,k) not in holes:
                    grid.append((6*i,u,k))
    assert grid==triples and len(set(triples))==652
    assert pairs==[(b,u) for b,u,k in triples if k==1] and len(set(pairs))==306
    assert {t[:2] for t in triples}==set(pairs)
    assert max(b*u*k for b,u,k in triples)==1098
    assert max(b for b,u,k in triples)==210 and max(k for b,u,k in triples)==35
    assert max(u for b,u,k in triples)==183
    oldpath=Path(__file__).resolve().parents[1]/'stage80'/'triples80.csv'
    old={tuple(map(int,t.split(','))) for t in oldpath.read_text().splitlines()[1:]}
    assert len(old)==10213 and set(triples)<=old
    return pairs,triples,worst,count,failures

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--pairs',action='store_true')
    group.add_argument('--triples',action='store_true')
    args=parser.parse_args()
    pairs,triples,worst,count,failures=audit()
    if args.pairs or args.triples:
        print('b,u' if args.pairs else 'b,u,k')
        for row in (pairs if args.pairs else triples):
            print(*row,sep=',')
    else:
        bound,v,b,u,k=worst
        print(f'{len(pairs)} pairs, {count} preliminary triples, {len(triples)} surviving triples.')
        print(f'Largest certified bound rounded up = {ceil(10**8*bound)}/100000000 at v={v}, b={b}, u={u}, k={k}.')
        print('Maximum b u k and witnesses:',max((b*u*k,b,u,k) for b,u,k in triples))
        print('First unsuccessful range counts:',dict(failures))
        print('Cubic k at b=6:',[k for b,u,k in triples if b==6 and u==3])
