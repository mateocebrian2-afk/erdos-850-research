"""Exact fifth-root certificates. Python 3 standard library only."""
import json
from fractions import Fraction as Q
from pathlib import Path
from check_cyclotomic import require, charts, separate, bound


def verify(u, f, bits, chunks):
    print('weight', Q(u,f), 'bits', bits)
    print('lo hi prime n m polynomials residues bound_at_most')
    last = 36578
    total = 0
    rows = []
    for idx in range(chunks):
        path = Path(__file__).with_name(f'fifth_{u}_{idx}.json')
        rows.extend(json.loads(path.read_text()))
    for lo,hi,ell,n,m,polys in rows:
        require(all(type(k) is int for k in (lo,hi,ell,n,m)) and
                last == lo < hi <= 63111 and min(n,m)>0 and polys and
                ell in (3,5,7,11,13), 'row or coverage')
        last = hi
        total += len(polys)
        for p in polys:
            charts(p,[1]*5,n,m,5,31,4,u,5*f)
        W = Q(n,31) + Q(m,5*u)
        peak = max(bound(p,W,endpoint,bits,5) for endpoint in (lo,hi) for p in polys)
        e = peak.numerator.bit_length()-peak.denominator.bit_length()
        e += int(Q(2)**e < peak)
        require(peak <= Q(2)**e, 'rounding')
        print(lo,hi,ell,n,m,len(polys),separate(polys,ell,5),f'2^{e}',flush=True)
    require(last == 63111, 'incomplete cover')
    print('verified',len(rows),'rows and',total,'polynomials',flush=True)


if __name__ == '__main__':
    verify(7,1,930,3)
    verify(65,9,1560,3)
    verify(31,4,2040,8)
