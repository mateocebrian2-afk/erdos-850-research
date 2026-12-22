"""Small mixed certificates with external witnesses. Python standard library only."""
from ast import literal_eval
from itertools import product
from math import prod
from pathlib import Path

# x, subset start, odd order, internal primes, external primes
DATA = (
    (20002925, 5, 3, (7,19963), (19,)),
    (20012283, 3, 3, (4002457,), (13,19)),
    (20018408, 8, 5, (2502301,), (11,41)),
    (20020608,48, 3, (2860087,), (13,19,31)),
    (20045767, 7, 3, (1279,), (13,)),
    (20047111, 7, 3, (7,31), (13,37)),
    (20049134,14, 3, (7,283), (13,19)),
    (20061848, 8, 3, (2507731,), (7,19)),
    (20067607, 7, 3, (20731,), (13,)),
    (20070968, 8, 3, (2007097,), (19,)),
    (20076248, 8, 3, (2509531,), (7,19)),
    (20083928, 8, 3, (2008393,), (19,)),
    (20084406, 6, 3, (7,19), (31,61)),
    (20095831, 7, 3, (7,2511979), (19,)),
    (20097027,27, 3, (487,), (19,)),
    (21821191, 7, 3, (11503,), (19,)),
)


def factor(n):
    s, f, p = [], 1, 2
    while p*p <= n:
        if n%p == 0:
            s.append(p)
            parity = 0
            while n%p == 0:
                n //= p
                parity ^= 1
            if parity:
                f *= p
        p += 1
    if n > 1:
        s.append(n)
        f *= n
    return tuple(s), f


def verify(x,t,ell,internal,external):
    S = tuple(factor(x+i)[0] for i in range(3))
    F = tuple(factor(t+i)[1] for i in range(3))
    P = set().union(*S)
    assert all(set(factor(t+i)[0]) <= set(S[i]) for i in range(3))
    assert set(internal) <= P and P.isdisjoint(external)
    assert all(factor(q)[0] == (q,) and (q-1)%(2*ell)==0 for q in internal+external)

    # Work directly with exponents modulo 2*ell and projected residues.
    def image(n,q):
        return pow(n,(q-1)//(2*ell),q)

    def options(i):
        exponents = [range(1 if F[i]%p == 0 else 2,2*ell+1,2) for p in S[i]]
        out = set()
        for e in product(*exponents):
            n = prod(p**a for p,a in zip(S[i],e))
            if all(image(n,q) == image(i-j,q)
                   for q in internal for j,s in enumerate(S) if j != i and q in s):
                out.add(tuple(image(n,q) for q in external))
        return out

    targets = [{tuple(image(a+i,q) for i in range(3)) for a in range(1,q-2)}
               for q in external]
    choices = [options(i) for i in range(3)]
    assert all(choices)
    for triple in product(*choices):
        assert any(row not in goal for row,goal in zip(zip(*triple),targets))
    print(x,"t",t,"F",F,"order",ell,"internal",internal,"external",external)
    return x,S,F


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checked = [verify(*row) for row in DATA]
    logged = []
    for line in Path("mixed_comparison.log").read_text().splitlines():
        if line.startswith("Audit "):
            _, x, tail = line.split(" ",2)
            stop = tail.index("))")+2
            logged.append((int(x),literal_eval(tail[:stop]),literal_eval(tail[stop:])))
    assert logged == checked
    print("All 15 comparison cases and the separate worked example verified.")
