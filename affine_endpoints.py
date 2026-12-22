"""Generate endpoint parameters directly from mandatory center primes."""
from math import prod
from collections import Counter
import endpoint_pool as ep
from inverse_supports import pool, split
from quartic_squarefree import fundamental, unit_power


def solve(rows, width):
    """Return a particular solution, kernel basis and rank, or None."""
    pivots = {}
    for mask, bit in rows:
        while mask:
            j = mask.bit_length()-1
            if j not in pivots:
                pivots[j] = (mask,bit)
                break
            a,b = pivots[j]
            mask ^= a
            bit ^= b
        if not mask and bit:
            return None

    def fill(x, homogeneous):
        for j in sorted(pivots):
            a,b = pivots[j]
            if ((a & x).bit_count() & 1) ^ (0 if homogeneous else b):
                x |= 1<<j
        return x

    return (fill(0,False), [fill(1<<j,True) for j in range(width)
                           if j not in pivots],len(pivots))


def external_rows(P,factors,q):
    """Use allowed residues of both endpoints at an odd prime outside P."""
    if q==2 or q in P:
        raise ValueError("external prime must be odd and outside the endpoint pool")
    H = {1}
    agenda = [1]
    while agenda:
        a = agenda.pop()
        for p in P:
            b = a*p%q
            if b not in H:
                H.add(b)
                agenda.append(b)
    pairs = [a for a in H if (a+2)%q in H]
    if not pairs:
        return [(0,1)],set()
    forced = set()
    rows = []
    if H <= {1,q-1}:
        negative = [p for p in P if p%q == q-1]
        rows.append((sum(1<<j for j,p in enumerate(factors) if p%q==q-1),1))
        if len(negative)==1:
            forced.add(negative[0])
    signs = {pow(a*(a+2),(q-1)//2,q) for a in pairs}
    if len(signs)==2:
        return rows,forced
    mask = sum(1<<i for i,p in enumerate(factors) if pow(p,(q-1)//2,q)==q-1)
    rows.append((mask,int(q-1 in signs)))
    return rows,forced


def system(P,B,external=()):
    # All primes of B must divide the center. Other center primes are allowed.
    P,B = pool(P),pool(B)
    factors = tuple(p for p in P if p not in B)
    rows = []
    for q in B:
        if q==2:
            rows.append((sum(1<<i for i,p in enumerate(factors) if p%4==3),1))
        else:
            rows.append((sum(1<<i for i,p in enumerate(factors)
                             if pow(p,(q-1)//2,q)==q-1),int(q%4==3)))
    left = set()
    for q in pool(external):
        extra,forced = external_rows(P,factors,q)
        rows.extend(extra)
        left.update(forced)
    if left == set(P):
        return factors,None
    return factors,solve(rows,len(factors))


def parameters(P,B,external=()):
    factors,solution = system(P,B,external)
    if solution is None:
        return
    x,basis,_ = solution
    # Gray code traverses the affine space with one basis-vector XOR per step.
    for i in range(1<<len(basis)):
        if i:
            x ^= basis[(i & -i).bit_length()-1]
        if x:
            yield prod(p for j,p in enumerate(factors) if x>>j&1)


def generate(P,B,exact=False,stats=None,external=()):
    """Yield center, d, k with endpoint primes in P and center containing B."""
    P,B = pool(P),pool(B)
    if stats is None:
        stats = Counter()
    for d in parameters(P,B,external):
        stats['units'] += 1
        unit = fundamental(d)
        if split(unit[1],P) is None:
            continue
        for k in ep.indices(d,unit,P):
            T,U = unit_power(unit,k,d)
            if any(T%q for q in B):
                continue
            if exact and split(T,B) is None:
                continue
            if split(U,P) is not None:
                yield T,d,k


if __name__=='__main__':
    P = ep.P
    for B in [(),(2,),(3,),(2,3),(7,59,181,3583),(251,383,7703),(1861,1731659)]:
        factors,sol = system(P,B)
        stats = Counter()
        out = sorted(generate(P,B,stats=stats))
        exact = [T for T,d,k in out if split(T,B) is not None]
        print('B',B,'columns',len(factors),'rank',sol[2] if sol else None,
              'units',stats['units'],'centers',len(out),'exact',exact)

    for P,B,Q in [((2,7,29,31),(3,5,13,23),()),
                  ((3,5,13,29),(2,7,11,71),()),
                  ((2,11,41,47,59,97),(),(3,43))]:
        factors,sol = system(P,B,Q)
        out = sorted(generate(P,B,external=Q))
        print("P",P,"B",B,"external",Q,"rank",sol[2] if sol else None,
              "parameters",len(list(parameters(P,B,Q))),"centers",out)

    P = (17239,48281,31721)
    assert list(parameters(P,(),(5,13,17))) == []
    print("forced left",P,"no parameters")
