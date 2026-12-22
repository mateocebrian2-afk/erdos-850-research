"""Generate all gap-one and gap-two pairs supported on a finite prime pool."""
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd, prod
import inverse_supports as inv
import quartic_squarefree as q
import verify_smaller as v

P = (2,3,5,7,11,13,17,19,23,29,31)


def indices(d, unit, primes):
    ranks = {v.rank_p(*unit,d,p) for p in primes if d%p}
    for k in sorted(ranks | {1}):
        if all(j in ranks for j in range(2,k+1) if k%j==0):
            yield k


def enumerate_centers(pool, stats):
    primes = inv.pool(pool)
    for size in range(1,len(primes)+1):
        for factors in combinations(primes,size):
            d = prod(factors)
            stats['parameters'] += 1
            unit = q.fundamental(d)
            if inv.split(unit[1],primes) is None:
                continue
            stats['viable'] += 1
            stats['subset_trials'] += 2**(len(primes)-size)
            for k in indices(d,unit,primes):
                stats['rank_trials'] += 1
                T,U = q.unit_power(unit,k,d)
                if inv.split(U,primes) is not None:
                    yield T,d,k


def extensions(gap,a,b):
    if gap==2:
        yield a+1,b+1
    else:
        yield a+2,b+2
        if a>1:
            yield a-1,b-1


def same_support(a,b):
    common = gcd(a,b)
    return v.strip_smooth(a,q.distinct_factors(common)) and v.strip_smooth(b,q.distinct_factors(common))


def audit(pool):
    primes = inv.pool(pool)
    stats = Counter()
    groups = defaultdict(list)
    for T,d,k in enumerate_centers(primes,stats):
        stats['centers'] += 1
        stats['largest_center'] = max(stats['largest_center'],T)
        for gap in (1,2):
            if gap==1 and T%2==0:
                continue
            a = (T-1)//(3-gap)
            left,right = inv.split(a,primes),inv.split(a+gap,primes)
            assert left is not None and right is not None
            groups[gap,left,right].append(a)
            stats['pairs_gap_'+str(gap)] += 1
    print('pool',primes)
    for (gap,L,R),starts in sorted(groups.items()):
        for a,b in combinations(sorted(starts),2):
            assert a<b
            print('match',gap,L,R,a,b)
            stats['matches_gap_'+str(gap)] += 1
            for i,j in extensions(gap,a,b):
                if same_support(i,j):
                    raise AssertionError(('collision',gap,a,b,i,j))
                stats['failed_extensions'] += 1
    print('totals',sorted(stats.items()))
    return stats


if __name__=='__main__':
    audit(P)
