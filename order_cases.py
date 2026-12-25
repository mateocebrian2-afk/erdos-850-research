"""Finite ranges for ORDER_BOUND.md. Run with assertions enabled."""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def quads():
    choices=[(a,v) for a in range(7,120) for v in range(1,20)
             if 6*v<a and 3*a<=23*v]
    for a,v in choices:
        for b,w in choices:
            if a>b and gcd(a,b)==1 and max(Q(a,v),Q(b,w))>Q(38,5):
                yield a,b,v,w


if __name__=='__main__':
    cases=list(quads())
    pairs=sorted({(a,b) for a,b,v,w in cases})
    assert {max(Q(a,v),Q(b,w)) for a,b,v,w in cases}=={Q(99,13),Q(61,8),Q(84,11),Q(107,14),Q(23,3)}
    if sys.argv[1:]==['--input']:
        for a,b in pairs:
            print(a,b,1891 if a>=61 else 29*a)
    else:
        print('quadruples',len(cases),'pairs',len(pairs))
        for ratio in [Q(99,13),Q(61,8),Q(84,11),Q(107,14),Q(23,3)]:
            group=[(a,b) for a,b,v,w in cases if max(Q(a,v),Q(b,w))==ratio]
            print(ratio,'quadruples',len(group),'pairs',len(set(group)))
        small=[(a,b,v,w) for a,b,v,w in cases if a<61]
        assert all(max(Q(a,v),Q(b,w))==Q(23,3) for a,b,v,w in small)
        print('below 61',len(small),'quadruples',len({(a,b) for a,b,v,w in small}),'pairs')
        if sys.argv[1:]==['--small']:
            for row in small:
                print(*row)
            sys.exit()
        rows=[list(map(int,s.split())) for s in Path(__file__).with_name('order_sieve.log').read_text().splitlines()]
        assert len(rows)==len(pairs)
        for (a,b),(i,j,start,stop,filtered,exact,hits) in zip(pairs,rows):
            assert (i,j)==(a,b)
            assert start==642//a and stop==((1891+a-1)//a if a>=61 else 29)
            assert 0<=exact<=filtered and hits==0
        print('filtered',sum(r[4] for r in rows),'exact',sum(r[5] for r in rows),'survivors',sum(r[6] for r in rows))
