"""Large-size part of CYCLOTOMIC_BOUND.md. Requires python-flint."""
import json
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from check_half import separate
from check_seven import local_order, upper_power

if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(None)
def source(name):
    assert Path(name).name == name and name.endswith('.json')
    return json.loads(Path(__file__).with_name(name).read_text())['polynomials']


def verify(num, den, bits):
    end = 29000
    L = Q(num,den)
    peak = Q()
    rows = json.loads(Path(__file__).with_name(f'reuse_{num}_{bits}.json').read_text())
    for lo,hi,a,b,mods in rows:
        assert type(lo) == type(hi) == int and lo == end < hi <= 90000
        end = hi
        pair = []
        for n,name,idx in (a,b):
            assert type(n) == type(idx) == int and idx >= 0
            p = tuple(map(tuple,source(name)[idx]))
            assert p and all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in p)
            assert len({(i,j) for i,j,c in p}) == len(p)
            for sign in (-1,1):
                assert 0 < n <= den*local_order(p,L,sign)
            W = Q(2*n,num)
            for t in (Q(lo,100000),Q(hi,100000)):
                value = Q()
                for i,j,c in p:
                    delta = t*i + (1-t)*j - W
                    assert delta < 0
                    e = max(bits*delta+Q(51,50)*W,-abs(c).bit_length()-50)
                    value += abs(c)*upper_power(e)
                assert value < 1
                peak = max(value,peak)
            pair.append(p)
        separate(*pair,mods)
    assert end == 90000
    print('ratio',L,'bits',bits,'intervals',len(rows),
          'upper bound',(1000*peak).__ceil__(),'/ 1000',flush=True)


if __name__ == '__main__':
    verify(215,28,5200)
    verify(192,25,6650)
