"""Generate all ordered supports from finite endpoint and middle prime pools."""
from itertools import combinations
from math import isqrt, prod
import quartic_squarefree as q
import middle_rank as m


def pool(values):
    values = tuple(sorted(set(values)))
    if any(p < 2 or q.distinct_factors(p) != (p,) for p in values):
        raise ValueError("prime pools only")
    return values


def required(k):
    return {k//j for j in range(1, k+1, 2) if k % j == 0}


def centers(d, primes):
    """d squarefree > 1, primes a validated tuple. Yield k, support, center."""
    unit = q.fundamental(d)
    ranks = {p: r for p in primes if (r := q.rank_prime(unit,d,p)) is not None}
    available = set(ranks.values())
    for k in sorted(available):
        need = required(k)
        if not need <= available:
            continue
        support = tuple(p for p,r in ranks.items() if r in need)
        M = prod(p**(m.t_valuation(unit,d,ranks[p],p) + m.vp(k//ranks[p],p))
                 for p in support)
        z = M*M-1
        if z % d == 0 and isqrt(z//d)**2 == z//d:
            yield k,support,M


def split(n, primes):
    out = []
    for p in primes:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
    return tuple(out) if n == 1 else None


def generate(endpoints, middle):
    P, A = pool(endpoints), pool(middle)
    for n in range(1,len(P)+1):
        for factors in combinations(P,n):
            d = prod(factors)
            for k,R,M in centers(d,tuple(p for p in A if d % p)):
                left,right = split(M-1,P),split(M+1,P)
                if left is not None and right is not None:
                    yield (left,R,right), M-1,d,k


def group(endpoints,middle):
    out = {}
    for key,t,d,k in generate(endpoints,middle):
        out.setdefault(key,[]).append((t,d,k))
    return out


if __name__ == '__main__':
    P = (2,3,5,7,11,13,17,19)
    A = tuple(p for p in range(2,98) if q.distinct_factors(p)==(p,))
    groups = group(P,A)
    print("Endpoint pool",P,"middle pool",A)
    for key in sorted(groups):
        print(key, groups[key])
    print("patterns",len(groups),"starts",sum(map(len,groups.values())),
          "maximum start",max(t for rows in groups.values() for t,d,k in rows),
          "repeated patterns",sum(len(rows)>1 for rows in groups.values()))
