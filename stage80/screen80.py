"""Exact scalar tests for the mathematical argument in TRIANGLE80.md.
Run with no arguments for the audit, --pairs or --triples for the CSVs.
All accept/reject tests use integers or fractions.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, gcd
import argparse

@lru_cache(None)
def log_unit(x):
    # x in [1,2]. Bound the tail of 2 atanh(z) geometrically.
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    y = 2 * sum(z**(2*i+1)/(2*i+1) for i in range(13))
    return y, y + 2*z**27/(27*(1-z*z))

@lru_cache(None)
def log_up(x):
    x = Q(x)
    assert x >= 1
    n = 0
    while x >= 2:
        n += 1
        x /= 2
    upper = n*log_unit(Q(2))[1] + log_unit(x)[1]
    return Q(ceil(10**10 * upper), 10**10)

@lru_cache(None)
def log_loss(u):
    # Only the distinct prime divisors of u enter.
    rem = u
    total = Q(0)
    for p in range(3,u+1,2):
        if rem % p == 0:
            total += log_up(p)/(p-1)
            while rem % p == 0:
                rem //= p
    assert rem == 1
    return total

def cap(u, v):
    if u > 279:
        return 1248
    bounds = [1128]
    if v == 31:
        bounds.append(970)
    if v < 1000 and u <= 211:
        bounds.append(1080)
    for top, cut in [(3,864),(5,900),(7,940),(21,1000),(61,1040),
                     (123,1080),(211,1110)]:
        if u <= top:
            bounds.append(cut)
    return min(bounds)

def height(lam,u):
    # Smallest multiple of 10^-6 with the required strict node count.
    lo, hi = 0, 10**6
    while hi-lo > 1:
        middle = (lo+hi)//2
        h = Q(middle,10**6)
        if lam*(h*h-h/u)>1:
            hi=middle
        else:
            lo=middle
    return Q(hi,10**6)

def test(b,u,v):
    # v=0 denotes d/(bu) <= 10000. Otherwise v bounds t/w from below.
    if v == 0:
        wmax = 450 if b*u <= 1674 else 784
        lam = min(Q(b*u,wmax), Q(5,2))
        eps = Q(1)
    else:
        lam = Q(b*u,cap(u,v))
        eps = Q(1,10000)
    pmin = max(Q('34.5'),Q('1.098')*v)
    H = height(lam,u)
    if H>=1 or H*u<1:
        return None
    assert lam*(H*H-H/u)>1
    k = 2*H*(lam+eps)
    if not 1<k<b:
        return None
    x = k-1
    # In the short range K <= k*10000*u. In all ranges K<d<2^50.
    logK = Q(35) if v else log_up(k*10000*u)
    simple = H+(Q('.694')+x*logK)/(pmin*b)
    if simple<1 and (not v or simple<Q('.99')):
        return simple, 'simple'
    if not v:
        return None
    n = lam*H*H+2*lam*H/u+eps*(1+Q(1,u))
    B = (k+n+eps/u)/2
    E = 2*lam*H/u+eps
    assert B*u >= x
    cost = Q('.694')*n+x*(1+log_up(B*u/x)+log_loss(u))+35*E
    normalized = H+cost/(pmin*b)
    if simple<1 and simple<=normalized:
        return simple, 'simple'
    if normalized < 1:
        return normalized, 'normalized'
    return None

def audit():
    assert log_up(2) < Q('.694')
    assert log_unit(Q(3,2))[0]+log_unit(Q(2))[0]>Q('1.098')
    assert 690000000000000 < 2**50 and 50*log_up(2)<35
    assert 10000*6834 <= 68340000 and 10000*1674 <= 17000000
    outer = [(b,u) for u in range(3,1140,2) for b in range(6,325,6)
             if b*u<=6834]
    pairs = []
    worst = {v: (Q(0),0,0,'') for v in (0,31,100,1000)}
    for b,u in outer:
        certs = {}
        for v in worst:
            result = test(b,u,v)
            if result is None:
                pairs.append((b,u))
                break
            certs[v]=result
        else:
            for v,(bound,kind) in certs.items():
                worst[v]=max(worst[v],(bound,b,u,kind))
    holes = {(84,13),(72,15),(48,23),(30,37),(24,45),(18,61)}
    expected = [(b,u) for b,u in outer if b*u<=1110 and (b,u) not in holes]
    assert pairs==expected, (set(pairs)-set(expected),set(expected)-set(pairs))
    old = {(b,u) for u in range(3,280,2) for b in range(6,1675//u+1,6)}
    assert len(outer)==2554 and len(old)==628
    assert len(pairs)==364 and set(pairs) <= old
    assert sum(b>324 for b,u in old)==40
    triples = [(b,u,k) for b,u in pairs for k in range(1,(cap(u,1000)-1)//(2*b)+1)
               if gcd(k,u)==1]
    assert len(triples)==10213
    assert max(k for _,_,k in triples)==92
    assert sum((b,u)==(6,3) for b,u,k in triples)==48
    return pairs,triples,worst

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--pairs',action='store_true')
    group.add_argument('--triples',action='store_true')
    args=parser.parse_args()
    pairs,triples,worst=audit()
    if args.pairs or args.triples:
        print('b,u' if args.pairs else 'b,u,k')
        for row in (pairs if args.pairs else triples):
            print(*row,sep=',')
    else:
        for v,(bound,b,u,method) in worst.items():
            n=ceil(10**7*bound)
            print(f'v={v} maximum cost <= {n}/10000000 at b={b}, u={u}, {method}')
        print(f'{len(pairs)} pairs, {len(triples)} triples. All rational checks passed.')
