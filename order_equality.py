"""Restrict the equality list in ORDER_BOUND.md. Run with assertions."""
from pathlib import Path
from order_cases import quads

if __name__=='__main__':
    small=[(a,b,v,w) for a,b,v,w in quads() if a<61]
    assert all(max(3*a*w,3*b*v)==23*v*w for a,b,v,w in small)
    extra=sorted({(a,b) for a,b,v,w in small if a>=53})
    assert all(b in (23,46) for a,b in extra)
    rows=[list(map(int,s.split())) for s in Path(__file__).with_name('order_46.log').read_text().splitlines()]
    assert len(rows)==len(extra)
    for (a,b),(i,j,start,stop,filtered,exact,hits) in zip(extra,rows):
        assert (i,j)==(a,b) and start==29 and stop==(1891+a-1)//a
        assert filtered>=exact>=0 and hits==0
    print('extra pairs',len(rows),'filtered',sum(r[4] for r in rows),'exact',sum(r[5] for r in rows),'survivors',sum(r[6] for r in rows))
    remaining=[t for t in small if t[0]<53]
    print('remaining pairs',len({(a,b) for a,b,v,w in remaining}),'quadruples',len(remaining))
    print('a b v w')
    for t in remaining:
        print(*t)
