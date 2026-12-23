"""Direct support assignments, positive controls and a two-block construction."""
from collections import defaultdict
from itertools import product, combinations
from math import gcd, prod

from cubic_ratio import primes
from cubic_residues import pairs
from endpoint_parity import classes
from shared_endpoints import states, compatible, witness, obstruction
from shared_residues import _centers, passes, MODULI
from shared_scan import parity


def assignments(P, B):
    # Enumerate absence, odd or positive even exponent on each possible side.
    # Both sides use 2 together. Positive even valuations are represented by 2.
    options = [[(0,0), (1,1), (1,2), (2,1)] if p == 2 else
               [(0,0), (1,0), (2,0), (0,1), (0,2)] for p in P]
    squares = {q: {i*i % q for i in range(1,q)} for q in P+B if q > 2}
    exact = defaultdict(set)
    union = defaultdict(set)
    for choice in product(*options):
        def mask(side, odd):
            return sum(1 << j for j, pair in enumerate(choice)
                       if pair[side] == 1 or (not odd and pair[side] == 2))
        a, b = mask(0, False), mask(1, False)
        l, r = mask(0, True), mask(1, True)
        if l == r or (2 in B and P and P[0] == 2 and (a | b) & 1):
            continue
        L, R = (prod(p for j,p in enumerate(P) if i >> j & 1) for i in (l,r))
        if L*R % 2 and (R-L) % 8 != 2:
            continue
        if any(-L % q not in squares[q] or R % q not in squares[q]
               for q in B if q > 2):
            continue
        if any((a >> j & 1 and 2*R % p not in squares[p]) or
               (b >> j & 1 and -2*L % p not in squares[p])
               for j,p in enumerate(P) if p > 2):
            continue
        exact[l,r].add((a,b))
        union[l,r].add(a | b)
    return exact, union


def small():
    values = (2,3,5,7,11,13,17)
    cases = comparisons = 0
    for flags in product(range(3), repeat=len(values)):
        P, B = (tuple(p for p,f in zip(values,flags) if f == j) for j in (1,2))
        exact, union = assignments(P,B)
        masks = list(states(P,B))
        assert {s[:2] for s in masks} == set(exact)
        for ordered, group in ((True,exact), (False,union)):
            feasible = False
            for s,t in combinations(masks,2):
                ok = s.product != t.product and bool(group[s[:2]] & group[t[:2]])
                assert compatible(s,t,ordered=ordered) == ok, (P,B,s,t)
                feasible |= ok
                comparisons += 1
            assert (witness(P,B,ordered=ordered) is not None) == feasible
        cases += 1
    print(cases, "pool pairs,", comparisons, "pair comparisons by direct assignment")


def rings():
    def direct(q, side):
        z, factors = side
        values = {z % q}
        for p in factors:
            powers = set()
            v = 1
            while v not in powers:
                powers.add(v)
                v = v*p*p % q
            values = {a*b % q for a in values for b in powers}
        return values

    count = 0
    for q in sorted(set(range(2,40)) | set(MODULI)):
        for f in product(range(3), repeat=4):
            a, b = ([p for p,flag in zip((2,3,5,7), f) if flag == i] for i in (1,2))
            for i,j in product((1,2),repeat=2):
                A, B = (prod(a)**i,a), (prod(b)**j,b)
                l, r = direct(q,A), direct(q,B)
                want = sum(1 << t for t in range(q) if (t-1)%q in l and (t+1)%q in r)
                assert _centers(q,A,B) == want
                count += 1
    print(count, "residue comparisons including composite moduli and nonunits")


def positive():
    # Keep real repeated ordered endpoint supports, without center equality.
    history = defaultdict(list)
    checked = 0
    for t in range(2,100002):
        key = tuple(primes(t-1)), tuple(primes(t+1))
        for u in history[key]:
            P = tuple(sorted(set(key[0]+key[1])))
            B = tuple(primes(gcd(t,u)))
            lookup = {s[:2]:s for s in states(P,B)}
            a,b = (lookup[parity(z-1,P),parity(z+1,P)] for z in (t,u))
            assert passes(P,prod(B),a,b), (t,u)
            checked += 1
        history[key].append(t)
    assert checked > 0
    print(checked, "actual repeated ordered endpoint pairs retained through start 100000")


def family():
    P = (19559, 8581, 110221, 1252021, 106261, 1210021, 1320901, 4966501, 4033261)
    Q = (3,7,11)
    D = prod(P)
    assert tuple(primes(D)) == tuple(sorted(P))
    for j,p in enumerate(P):
        assert p % 8 == (5 if j else 7)
        for q, negative in ((3,{0}), (7,{1,2}), (11,{5,6}), (5,{0})):
            assert p % q == (q-1 if j in negative else 1)
            if 1 <= j <= 4:
                assert (p*p-1) % (q*q)
        for i,r in enumerate(P[:j]):
            neg = (i,j) in ((1,3),(2,4),(5,7),(6,8))
            assert pow(p,(r-1)//2,r) == (r-1 if neg else 1)
    expected = {P[0]*P[i]*P[i+2]*P[j]*P[j+2] for i in (1,2) for j in (5,6)}
    assert set(classes(P,Q)) == expected
    choices = list(states(P,Q))
    assert len(choices) == 4 and all(s[:2] == s[2:] for s in choices)
    assert witness(P,Q,ordered=False) is None
    h = prod(Q)
    v = 1 + D*((-1-pow(D,-1,h)) % h)
    v += D*h*((13-v)*pow(D*h,-1,169) % 169)
    assert v % 169 == 13
    for u,v in ((((D+1)//2)**2, ((D-1)//2)**2), (v+D,v)):
        assert u-v == D and gcd(u,v) == 1 and obstruction(u,v,Q)
        for q in (16,27,25,49,121,3*5*7*11):
            assert (0,0) in pairs(u,v,q)
    print("Two blocks: four distinct classes, no common union, both ratios excluded")


if __name__ == "__main__":
    assert __debug__
    small()
    rings()
    positive()
    family()
