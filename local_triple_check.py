"""Erdős #850: exact local witnesses and an independent external obstruction.

Python 3.10+, standard library. All congruences use ordinary integer arithmetic.
"""
from itertools import product
from math import gcd, isqrt, lcm, prod

X = 41942881
GROUPS = ((1319, 31799), (3719, 5639), (2251, 6211))
SUPPORT = (GROUPS[0], (2,) + GROUPS[1], (3,) + GROUPS[2])
PRIMES = tuple(sorted(set().union(*SUPPORT)))
CHANGES = (1, prod(GROUPS[1]), prod(GROUPS[2]))
F = (X, 2, 3)


def hypotheses():
    assert len(PRIMES) == 8
    for p in PRIMES:
        assert p >= 2 and all(p % j for j in range(2, isqrt(p)+1))
        assert p == 2 or p % 4 == 3
    assert tuple(map(prod,SUPPORT)) == (X,X+1,X+2)
    for i, group in enumerate(GROUPS):
        w = CHANGES[i]
        assert (X+i) == F[i]*w
        assert prod(p for p in group if w % p == 0) == w
        assert any((w-1) % ((g*g-1) & -(g*g-1)) == 0 for g in group)
        for p in group:
            assert all((r-1) % p for r in PRIMES if r != p)
        for r in PRIMES:
            if r != 2 and r not in group:
                assert pow(w,(r-1)//2,r) == 1
                if r != 3:
                    assert any(pow(g,r-1,r*r) != 1 for g in group)
    print("All-power lifting hypotheses verified for", X, "and", F)


def witness(i, depth):
    """Extra exponents for one coordinate. Never expand the huge integers."""
    group = GROUPS[i]
    other = [r for r in PRIMES if r not in group and r != 2]
    odd = lcm(*(r**(depth-1)*((r-1)//2) for r in other))
    exponent = {g: odd if CHANGES[i] % g == 0 else 0 for g in group}

    def value(m):
        return (X+i)*prod(pow(g,e,m) for g,e in exponent.items()) % m

    # Restore the base value at 2 while preserving every odd unit residue.
    g = group[0]
    a = ((g*g-1) & -(g*g-1)).bit_length()-1
    assert (CHANGES[i]-1) % (1 << a) == 0
    for j in range(a,depth):
        m = 1 << (j+1)
        if prod(pow(p,e,m) for p,e in exponent.items()) % m != 1:
            exponent[g] += (2*odd) << (j-a)
        assert value(m) == (X+i) % m

    # At p in a different block, the required value is i-owner modulo p^depth.
    for owner, block in enumerate(GROUPS):
        if owner == i:
            continue
        for p in block:
            g = next(g for g in group if pow(g,p-1,p*p) != 1)
            step = (p-1)*lcm(2**depth, *(r**(depth-1)*(r-1) for r in other if r != p))
            assert step % p
            target = i-owner
            for j in range(1,depth):
                # Correct one base-p digit by the binomial theorem.
                m = p**(j+1)
                v = value(m)
                assert (v-target) % (p**j) == 0
                slope = (pow(g,step,m)-1)//(p**j)
                assert slope % p
                digit = ((target-v)//(p**j) * pow(v*slope,-1,p)) % p
                exponent[g] += step*digit
                assert value(m) == target % m
                step *= p
    period = lcm(2**depth, *(r**(depth-1)*(r-1) for r in other))
    for g in group:
        exponent[g] += depth*period
    return exponent


def replay():
    E = prod(PRIMES)
    for depth in (1,2,3,4,8,16,32):
        modulus = E**depth
        centers = []
        for i in range(3):
            extra = witness(i,depth)
            assert set(extra) == set(GROUPS[i])
            assert min(extra.values()) >= depth
            assert prod(p for p,e in extra.items() if e % 2) == CHANGES[i]
            residue = (X+i)*prod(pow(p,e,modulus) for p,e in extra.items())
            centers.append((residue-i) % modulus)
        assert len(set(centers)) == 1
        assert (centers[0]-X) % (6**depth) == 0
        for j,group in enumerate(GROUPS):
            assert (centers[0]+j) % (prod(group)**depth) == 0
        print("Simultaneous witness at E^%d verified (%d bits)" % (depth,modulus.bit_length()))


def choices(i):
    # Directly enumerate squarefree parts. Test each foreign odd prime by
    # a set of actual square residues instead of a character matrix.
    foreign = [(j,p) for j,s in enumerate(SUPPORT) if i != j for p in s if p != 2]
    squares = {p: {a*a % p for a in range(1,p)} for _,p in foreign}
    for bits in product((0,1), repeat=len(SUPPORT[i])):
        d = prod(p for p,b in zip(SUPPORT[i],bits) if b)
        if all((i-j)*d % p in squares[p] for j,p in foreign):
            yield d


def residues(i, m):
    # Enumerate each finite orbit directly at the three external moduli.
    result = {1}
    for p in SUPPORT[i]:
        assert gcd(p,m) == 1
        e = 1 if F[i] % p == 0 else 2
        orbit = {pow(p,e+2*j,m) for j in range(m)}
        result = {a*b % m for a,b in product(result,orbit)}
    return result


def exclusion():
    options = [sorted(choices(i)) for i in range(3)]
    print("Individual squarefree parts", options)
    assert options == [[X], [2,X+1], [1,3,13980961,X+2]]
    keep = []
    for d in product(*options):
        # The first and third entries are odd. Their square factors are 1 mod 8.
        if (d[2]-d[0]) % 8 != 2:
            continue
        w = tuple((X+i)//f for i,f in enumerate(d))  # squarefree anchor
        if len(set(w)) == 3:
            keep.append(d)
    assert keep == [F]
    for m,expected in ((5,[1]), (13,[7]), (65,[])):
        sets = [residues(i,m) for i in range(3)]
        starts = [t for t in range(m) if all((t+i)%m in A for i,A in enumerate(sets))]
        assert starts == expected
        print("Modulus",m,"possible starts",starts)
        if m == 65:
            print("Coordinate sets", [sorted(A) for A in sets])
    print("No distinct positive partner for", X)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    hypotheses()
    replay()
    exclusion()
