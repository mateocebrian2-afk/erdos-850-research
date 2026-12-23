"""Simultaneous power classes for Erdős #850. Run from the repository root."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, prod
from legendre_rank_check import lifted_matrices, mulvec, sieve, support
from thue_rank import classify, rows_for, shift_test, values

if not __debug__:
    raise RuntimeError("Enable assertions")

smallest = sieve(100002)
primes = [q for q in range(3, 500) if smallest[q] == q]

LARGE = [
    (10000000000000000003180, ((2, 5, 41, 103, 191, 2235377, 277309519), (7, 180312497, 7922753288539), (2, 3, 13, 47, 526822841, 5177772247)), 1, 8, 31),
    (10000000000000000003718, ((2, 19, 113, 227, 37957, 270283928623), (3, 278933729, 11950269855437), (2, 5, 7, 71, 35339, 14234078741671)), 1, 104, 37),
    (10000000000000000003980, ((2, 3, 5, 1801, 5431, 17039436719843), (11, 47, 2749, 3340487, 2106322811), (2, 440464919, 11351641831889)), 1, 4, 13),
]


def support_at(x):
    return tuple(support(x+i, smallest) for i in range(3))


def pending():
    for x in range(1, 100001):
        S = support_at(x)
        if min(map(len, S)) >= 2 and classify(x, S)[0] == 'open':
            yield x


def parity(x, S):
    pools = []
    L = lifted_matrices(S)
    for i, s in enumerate(S):
        basis = L[i]
        masks = [mulvec(basis, a) for a in range(1 << len(basis))]
        pools.append([prod(p for j,p in enumerate(s) if (m >> j) & 1) for m in masks])
    return [t for t in product(*pools)
            if len(set(t)) == 3 and (x%2 == 0 or t[0]%8 == t[2]%8 == 1)]


def initial(x, S, r):
    if r == 2:
        return parity(x, S)
    V = [values(S[i], tuple(map(tuple, rows_for(S, i, r))), r) for i in range(3)]
    triples = [t for t in product(*V) if t.count(1) < 2]
    return shift_test(x, S, r, V, triples)


@lru_cache(None)
def signatures(q, k):
    h = (q-1)//k
    return {tuple(pow(y+i, h, q) for i in range(3)) for y in range(1, q-2)}


def external(x, S, d, triples):
    if not triples:
        return [], 0
    for q in primes:
        k = gcd(d, q-1)
        if k == 1 or any(q in s for s in S):
            continue
        masks = signatures(q, k)
        if len(masks) == k**3:
            continue
        h = (q-1)//k
        assert tuple(pow(x+i, h, q) for i in range(3)) in masks
        triples = [t for t in triples
                   if tuple(pow((x+i)*z, h, q) for i,z in enumerate(t)) in masks]
        if not triples:
            return [], q
    return triples, None


def combine(S, T, U, d, r):
    # Reduce the new change exponents modulo dr to keep integers small.
    a, b = r*pow(r, -1, d), d*pow(d, -1, r)
    def mix(s, u, v):
        out = 1
        for p in s:
            e = 0
            while u%p == 0:
                u //= p
                e += a
            while v%p == 0:
                v //= p
                e += b
            out *= p**(e % (d*r))
        assert u == v == 1
        return out
    return [tuple(mix(s, u, v) for s,u,v in zip(S,t,w)) for t in T for w in U]


def close414():
    # The middle and right entries are 25 and 26 times rational sixth powers.
    # Alternative local proof and the small orders used in section 4.
    assert {2*pow(13,f,16)%16 for f in range(1,9,2)} == {10}
    assert pow(5,6,9) == pow(83,6,9) == pow(23,6,169) == 1
    assert pow(-24,41,83) == 1 and pow(2,41,83) == 82
    for p,q,n in [(83,23,22),(13,23,11),(23,83,41),(13,83,82)]:
        assert all(pow(p,j,q)!=1 for j in range(1,n))
        assert pow(p,n,q) == 1 and pow(p,n,q*q) != 1
    pairs = []
    for base, u, v, target in [(25, 5, 83, 1), (26, 2, 13, 2)]:
        pairs.append([(a,b) for a,b in product(range(11), repeat=2)
                      if base*pow(u, 6*a, 23)*pow(v, 6*b, 23)%23 == target])
    todo = list(product(*pairs))
    print("414 modulo 23", len(todo))
    for q in (67, 89):
        def possible(row, base, u, v, i):
            a,b = row
            z = base*pow(u, 6*a, q)*pow(v, 6*b, q)
            return {(z*pow(j, 66, q)-i)%q for j in range(1, q)}
        todo = [(A,B) for A,B in todo if
                possible(A,25,5,83,1) & possible(B,26,2,13,2)]
        print("414 after", q, len(todo))
    assert not todo


def classify_joint(x, S, verbose=False):
    W, d = None, 1
    for r in (2, 3, 5, 7):
        U, q = external(x, S, r, initial(x, S, r))
        if not U:
            return r, q
        if d == 1:
            W = U
        else:
            W, q = external(x, S, d*r, combine(S, W, U, d, r))
        d *= r
        if verbose:
            print(x, "degree", r, "single", len(U), "joint", d, len(W))
        if not W:
            return d, q
        if x == 414:
            # Positive control at every accumulated degree.
            assert len(W) == 1
            for i, s in enumerate(S):
                a, b = (x+i)*W[0][i], 24+i
                for p in s:
                    diff = 0
                    while a%p == 0:
                        a //= p
                        diff += 1
                    while b%p == 0:
                        b //= p
                        diff -= 1
                    assert diff%d == 0
                assert a == b == 1
    assert x == 414
    close414()
    return 66, 89


def run():
    from audit_joint_degrees import audit
    from audit_thue import check_support
    starts = list(pending())
    assert len(starts) == 1654
    counts, late = Counter(), []
    for x in starts:
        S = support_at(x)
        d, q = classify_joint(x,S,x == 414)
        audit(x, S, d, q)
        counts[d] += 1
        if d not in (2, 3, 6):
            late.append((x, d, q))
    print("starts", len(starts), "by first excluding degree", sorted(counts.items()))
    print("after degree six (start, degree, final prime)", late)
    for x,S,n,m,last in LARGE:
        check_support(x,S)
        assert classify(x,S)[0] == 'open'
        assert len(external(x,S,2,initial(x,S,2))[0]) == n
        assert len(external(x,S,3,initial(x,S,3))[0]) == m
        assert classify_joint(x,S) == (6,last)
        audit(x,S,6,last)
        print("large", x, "single counts", n,m, "last prime",last)
    print("Direct recheck passed for all exclusions.")


if __name__ == '__main__':
    run()
