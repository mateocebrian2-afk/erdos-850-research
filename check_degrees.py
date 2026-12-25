"""Generate and audit the ordered list for PAIR_BOUND.md. Requires assertions."""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def targets():
    choices=[(a,v) for a in range(7,84) for v in range(1,14) if 6*v<a and 2*a<=15*v]
    groups={}
    for a,v in choices:
        for b,w in choices:
            if a<=b or gcd(a,b)!=1:
                continue
            L,M=sorted((Q(a,v),Q(b,w)),reverse=True)
            if L<Q(22,3) or (a>=51 and L==Q(22,3)):
                continue
            groups.setdefault((a,b),[]).append((L,M))
    assert len(groups)==479 and sum(map(len,groups.values()))==827
    for (a,b),cases in sorted(groups.items()):
        if all(M<=7 for L,M in cases):
            N=465
        elif (a,b)==(22,15):
            assert all(M<=Q(22,3) for L,M in cases)
            N=770
        else:
            N=986
        yield a,b,N


if __name__=='__main__':
    if sys.argv[1:]==['--input']:
        for row in targets():
            print(*row)
    else:
        rows=[list(map(int,s.split())) for s in Path(__file__).with_name('pair_sieve.log').read_text().splitlines()]
        expected=list(targets())
        assert len(rows)==len(expected)
        for (a,b,N),(i,j,start,stop,filtered,exact,hits) in zip(expected,rows):
            assert (i,j)==(a,b)
            assert start==((918 if a>=51 else 315)-2)//a and stop==(N+a-1)//a
            assert 0<=exact<=filtered and hits==0
        for N in [465,770,986]:
            group=[r for r,t in zip(rows,expected) if t[-1]==N]
            print(N,len(group),sum(r[4] for r in group),sum(r[5] for r in group),sum(r[6] for r in group))
