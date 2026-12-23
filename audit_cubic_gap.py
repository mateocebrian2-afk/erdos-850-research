"""Re-enumerate W directly, compare all modular projections and check the small-start log."""
from ast import literal_eval
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path
import cubic_gap as cg


@lru_cache(None)
def split(n):
    factors = {}
    t = n
    for p in range(2, n+1):
        if p*p > t:
            break
        while t % p == 0:
            t //= p
            factors[p] = factors.get(p, 0)+1
    if t > 1:
        factors[t] = 1
    return factors


def allocations(n):
    # For each prime power distribute the exponent over all three slots.
    choices = [[(p**a, p**b, p**(h-a-b)) for a in range(h+1) for b in range(h-a+1)]
               for p,h in split(n).items()]
    for row in product(*choices):
        yield tuple(prod(v) for v in zip(*row))


def direct_shapes():
    for w in range(900, 8000):
        if sum(h >= 2 for h in split(w).values()) < 3:
            continue
        for W in allocations(w):
            if gcd(W[0]*W[2], W[1]) != 1 or gcd(W[0], W[2]) > 2:
                continue
            drop = [[p for p,h in split(a).items() if h % 2 == 0] for a in W]
            for P in product(*drop):
                if len(set(P)) != 3:
                    continue
                assert 2 in P
                if split(W[P.index(2)])[2] != 2:
                    continue
                assert all(split(a)[p] == 2 for p,a in zip(P,W))
                e = 1 if P[1] == 2 else 2
                if w < 1000*e**3:
                    yield e,P,W


@lru_cache(None)
def all_A(v):
    return [A for A in allocations(v) if all(gcd(A[i], A[i-1]) == 1 for i in range(3))]


def direct_rows():
    for e,P,W in direct_shapes():
        odd = prod(p for p in split(prod(W)) if p != 2)
        for v in range(prod(W)//e**3+1, 1001):
            if gcd(odd, v) != 1:
                continue
            for A in all_A(v):
                if v%2 == 0 and (e==1 or A[1]%2==0 or prod(W)%8==0 or A[P.index(2)]%2==0):
                    continue
                yield e,P,W,A


def local(e,P,W,A,q):
    # Enumerate each normalized product g_i, bucket by upper start, then
    # compare individual positive powers using cleared denominators.
    possible = []
    for i in range(3):
        R = {}
        for g in range(q):
            for y in range(q):
                if (y+i)*W[i] % q == A[i]*g**3 % q and (g == 0) == ((y+i)%q == 0):
                    R.setdefault(y,[]).append(g)
        possible.append(R)
    for y in set(possible[0]) & set(possible[1]) & set(possible[2]):
        for g in product(*(a[y] for a in possible)):
            for i in range(3):
                left = e*A[i]*g[i]**2 - W[i]*g[i-1]*g[i-2]
                if not any((left-e*W[i]*pow(P[i],j,q)) % q == 0 for j in range(1,q)):
                    break
            else:
                return True
    return False


def main():
    assert set(direct_shapes()) == set(cg.shapes())
    rows = set(direct_rows())
    assert rows == set(cg.coefficients())
    print("Independent coefficient count", len(rows))
    checked = 0
    for e,P,W,A in list(rows):
        result = all(any((A[i]*(i-j)**2 - W[i]*pow(P[i],3*t,q)) % q == 0
                         for t in range(1,q))
                     for j in range(3) for q in split(W[j]) if q > 2
                     for i in range(3) if i != j)
        assert result == cg.at_drops(P,W,A)
        if not result:
            rows.remove((e,P,W,A))
    for q in cg.TESTS:
        for e,P,W,A in list(rows):
            if prod(W) % q == 0:
                continue
            result = local(e,P,W,A,q)
            assert result == cg.possible(e,P,tuple(t%q for t in W),tuple(t%q for t in A),q)
            checked += 1
            if not result:
                rows.remove((e,P,W,A))
    assert len(rows)==2
    for e,P,W,A in rows:
        i = P.index(2)
        assert A[i]==19 and W[i]==4 and A[1]==13 and P[2-i]==5
        assert {k for k in range(4) if (19-2**(3*k))%5==0} == {2}
        assert {k for k in range(4) if (19-4*2**(3*k))%13==0} == {1}
    print("Independent local comparisons", checked, "final rows excluded", len(rows))
    total = Counter()
    end = 0
    lines = Path("cubic_gap_starts.log").read_text().splitlines()
    for line in lines[:-2]:
        a,b,raw = line.split(' ',2)
        h = Counter(dict(literal_eval(raw)))
        assert end+1 == int(a) and h['open']==0
        assert sum(h[s] for s in ('local','single','Pell'))==int(b)-end
        total.update(h)
        end = int(b)
    assert end==1000000 and dict(total)==dict(literal_eval(lines[-2][7:]))
    print("Small-start log checked through", end)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
