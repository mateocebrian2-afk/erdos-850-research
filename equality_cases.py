"""Enumerate the equality cases in EQUALITY_BOUND.md and check the sieve logs."""
from fractions import Fraction as Q
from pathlib import Path
import sys
from order_cases import quads

if not __debug__:
    raise RuntimeError("Enable assertions")


def previous():
    lines=Path(__file__).with_name('order_equality.log').read_text().splitlines()
    rows=[tuple(map(int,line.split())) for line in lines[3:]]
    assert rows==[u for u in quads() if u[0]<53]
    assert len(rows)==68 and len({u[:2] for u in rows})==54
    for a,b,v,w in rows:
        assert max(Q(a,v),Q(b,w))==Q(23,3)
        assert ((a,v) in [(23,3),(46,6)]) != ((b,w) in [(23,3),(46,6)])
        yield a,b,v,w,min(Q(a,v),Q(b,w))


def check(name,expected):
    rows=[list(map(int,s.split())) for s in Path(__file__).with_name(name+'.log').read_text().splitlines()]
    assert len(rows)==len(expected)
    for (a,b,N),(i,j,start,stop,filtered,exact,hits) in zip(expected,rows):
        assert (i,j)==(a,b) and start==29 and stop*a==N
        assert filtered>=exact>=0 and hits==0
    print(name,'pairs',len(rows),'filtered',sum(r[4] for r in rows),
          'exact',sum(r[5] for r in rows),'survivors',sum(r[6] for r in rows))


if __name__=='__main__':
    initial=list(previous())
    cases=[row for row in initial if row[4]>7]
    assert len(cases)==len({row[:2] for row in cases})==19
    prog=sorted((a,b,36*a) for a,b,v,w,M in cases if b in (23,46))
    other=sorted((a,b,(34 if a==23 else 32)*a) for a,b,v,w,M in cases if a in (23,46))
    assert len(prog)==12 and len(other)==7
    if sys.argv[1:] in (['--input'],['--audit']):
        for row in (other if sys.argv[1:] == ['--input'] else prog+other):
            print(*row)
        sys.exit()
    assert not sys.argv[1:]
    print('M <= 7 excluded at 667 bits',len(initial)-len(cases))
    check('eq_progression',prog)
    check('eq_other',other)
    lower={(a,b):N for a,b,N in prog+other}
    limits=[(Q(22,3),1044),(Q(15,2),1332)]
    for cap,N in limits:
        excluded=[r for r in cases if r[4]<=cap and lower[r[:2]]>=N]
        cases=[r for r in cases if r not in excluded]
        print('M <=',cap,'excluded at',N,'bits',len(excluded),'remaining',len(cases))
    print('a b v w M inclusive_lower_log2P exclusive_upper_log2P')
    for a,b,v,w,M in cases:
        upper=min([1891]+[N for cap,N in limits if M<=cap])
        print(a,b,v,w,M,lower[a,b],upper)
