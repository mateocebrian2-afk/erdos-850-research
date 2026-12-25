"""Enumerate the two degree ranges for WINDOW.md. Use enabled assertions."""
from fractions import Fraction as Q
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")


def targets():
    # The larger exponent is a. A power b dividing a is ruled out analytically.
    allowed={a:[Q(a,v) for v in range(1,17) if 6*v<a and 4*a<=31*v] for a in range(7,100)}
    for a in range(23,100):
        for b in range(7,a):
            if a%b==0:
                continue
            possible=[max(L,M) for L in allowed[a] for M in allowed[b] if max(L,M)>Q(15,2)]
            if not possible:
                continue
            N=(1216 if a<53 else 1590) if min(possible)<=Q(38,5) else 644
            yield a,b,N


if __name__=='__main__':
    if sys.argv[1:]==['--input']:
        for row in targets():
            print(*row)
    else:
        expected=list(targets())
        rows=[list(map(int,s.split())) for s in Path(__file__).with_name('window_sieve.log').read_text().splitlines()]
        assert len(rows)==len(expected)
        for (a,b,N),(i,j,start,stop,filtered,exact,hits) in zip(expected,rows):
            assert (i,j)==(a,b)
            assert start==366//a and stop==(N+a-1)//a
            assert 0<=exact<=filtered and hits==0
        for N in [644,1216,1590]:
            group=[r for r,t in zip(rows,expected) if t[-1]==N]
            print(N,len(group),sum(r[4] for r in group),sum(r[5] for r in group),sum(r[6] for r in group))
        # Remaining numerical possibilities, without testing the bases.
        from math import gcd
        residual=[]
        for a,b,N in expected:
            if gcd(a,b)!=1:
                continue
            if any(6*v<a and 6*w<b and Q(38,5)<max(Q(a,v),Q(b,w))<=Q(31,4)
                   for v in range(1,17) for w in range(1,17)):
                residual.append((a,b))
        print('remaining degree pairs through 99',len(residual),'through 52',sum(a<=52 for a,b in residual))
