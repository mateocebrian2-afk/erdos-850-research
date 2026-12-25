"""Odd root certificates. Run with Python 3 and the standard library."""
from check_cyclotomic import require, charts, separate, bound, product
from pathlib import Path
from fractions import Fraction as Q
import json


def verify(D):
    rows = json.loads(Path(__file__).with_name(f'cyclotomic_{D}.json').read_text())
    phi = {1:[-1,1], D:[1]*D}
    require(D in (3,5) and product(phi[1],phi[D])==[-1]+[0]*(D-1)+[1], 'degree')
    ends = {1:29000, D:29000}
    crossed = False
    print('D d lo hi primes n m polys triples bound_at_most')
    for d,lo,hi,mods,n,m,polys in rows:
        if D == d == 5 and ends[5] == 36578:
            require(not crossed and lo == 63111, 'order-five window')
            ends[5] = 63111
            crossed = True
        require(all(type(k) is int for k in (d,lo,hi,n,m)) and
                d in ends and ends[d] == lo < hi <= 90000 and
                min(n,m) > 0 and polys, 'row or coverage')
        require(all(type(k) is int and k in (3,5,7,11,13,17,19) for k in mods)
                and (mods == [3] or len(set(mods)) == 3), 'bad primes')
        W = Q(D*n+m,31*D)
        ends[d] = hi
        for f in polys:
            charts(f,phi[d],n,m,D,31,4,31,4*D)
        peak = max(bound(f,W,t,644,D) for f in polys for t in (lo,hi))
        e = peak.numerator.bit_length()-peak.denominator.bit_length()
        e += int(Q(2)**e < peak)
        require(peak <= Q(2)**e, 'rounding')
        count = sum(separate(polys,ell,D) for ell in mods)
        print(D,d,lo,hi,mods,n,m,len(polys),count,f'2^{e}',flush=True)
    require(D == 3 or crossed, 'window endpoints')
    require(set(ends.values()) == {90000}, 'incomplete cover')
    print('verified',len(rows),'rows and',sum(len(r[-1]) for r in rows),'polynomials')


if __name__ == '__main__':
    verify(3)
    verify(5)
