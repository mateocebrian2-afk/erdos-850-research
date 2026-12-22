"""Finite hypotheses for the all-powers example and independent sieve controls."""
from itertools import product
from math import gcd, isqrt, prod

import mixed_characters as mc
import verify_smaller as v

X = 21821191
A = ((7,271,11503), (739,3691), (139,17443))
S = (A[0], (2,)+A[1], (3,)+A[2])
P = tuple(sorted(set().union(*S)))
F = (7,2,1)
W = (271*11503,739*3691,139*17443)


def example():
    assert len(P) == 9
    for p in P:
        assert all(p % j for j in range(2,isqrt(p)+1))
        assert p == 2 or p % 4 == 3
    for i,group in enumerate(A):
        assert X+i == (7+i)*W[i]
        assert tuple(v.distinct_factors(X+i)) == S[i]
        assert tuple(v.distinct_factors(7+i)) == ((7,),(2,),(3,))[i]
        assert (7+i)//F[i] == isqrt((7+i)//F[i])**2 and (7+i)%F[i] == 0
        assert prod(p for p in group if W[i]%p == 0) == W[i]
        for p in group:
            assert all((r-1)%p for r in P if r != p)
        for r in P:
            if r in group or r == 2:
                continue
            assert pow(W[i],(r-1)//2,r) == 1
            if r != 3:
                assert any(pow(g,r-1,r*r) != 1 for g in group)
        g = group[0]
        assert (W[i]-1) % ((g*g-1) & -(g*g-1)) == 0
    print("All inner lifting hypotheses and external subset checked",X,F)
    # Includes composites and large prime powers, and some factors of 42.
    for m in (5,13,19,65,19**7,5*13*19*37,2**10*3**7*7**4*19):
        for i in range(3):
            assert gcd(W[i],m) == 1
            assert (7+i)*pow(W[i],2*m*prod(p-1 for p in v.distinct_factors(m)),m)%m == (7+i)%m

    # Direct square-residue enumeration and cubic check. No use of the new sieve.
    assert tuple(pow(p,3834,11503) for p in S[2]) == (467,11035,1)
    assert pow(2,3834,11503) == 467 and pow(467,3,11503) == 1
    assert 467*11035 % 11503 == 1
    assert tuple(pow(p,6,19) for p in S[2]) == (7,11,1)
    assert 7*11 % 19 == 1 and 7**3 % 19 == 1
    squares = {i*i%19 for i in range(1,19)}
    starts = [t for t in range(19) if all((t+j)*d%19 in squares for j,d in enumerate(F))]
    assert starts == [7,9]
    assert [pow(t+2,6,19) for t in starts] == [11,1]
    # Enumerate all actual exponents mod 6 rather than transform a character.
    exps = list(product((2,4,6),repeat=3))
    pairs = {(prod(p**e for p,e in zip(S[2],row))%11503,
              prod(p**e for p,e in zip(S[2],row))%19) for row in exps}
    # Here only sixth powers, not the bases, depend on exponents mod 3.
    assert {pow(b,6,19) for a,b in pairs if pow(a,3834,11503) == 467} == {7}
    print("Mixed obstruction",11503*19,"starts mod 19",starts,"sixth powers 11, 1 vs 7")

    opts = []
    for i,s in enumerate(S):
        divisors = [prod(p for j,p in enumerate(s) if (b>>j)&1) for b in range(1<<len(s))]
        opts.append([d for d in divisors if all(pow(d*(i-j),(p-1)//2,p)==1
                     for j,t in enumerate(S) if j!=i for p in t if p>2)])
    assert opts == [[7,X],[2,(X+1)//4],[1,(X+2)//9]]
    classes = (X,(X+1)//4,(X+2)//9)
    remaining = []
    for f in product(*opts):
        changes = [r*t//gcd(r,t)**2 for r,t in zip(classes,f)]
        if len(set(changes)) != 3:
            continue
        if any(not any(all(pow((a+i)*d,(p-1)//2,p) == 1
                           for i,d in enumerate(f)) for a in range(p)) for p in (5,)):
            continue
        remaining.append(f)
    assert remaining == [F,(7,5455298,1)]
    for f in remaining:
        assert [t for t in range(19) if all((t+j)*d%19 in squares for j,d in enumerate(f))] == starts
    assert mc.screen(S,F,3,external=(19,)) == ("single",(19,))
    print("Classes after Størmer and 5",remaining,"then excluded")


def brute(S, F, ell, external):
    # Direct Cartesian product of exponents with the requested parity.
    # Compare powers of the products to the complete set of target tuples.
    internal = set().union(*S)
    def residues(i):
        choices = [range(1 if F[i]%p == 0 else 2,2*ell+1,2) for p in S[i]]
        for row in product(*choices):
            z = prod(p**a for p,a in zip(S[i],row))
            if all(pow(z,(r-1)//ell,r) == pow(i-j,(r-1)//ell,r)
                   for j,s in enumerate(S) if j != i
                   for r in s if (r-1)%ell == 0):
                yield z
    primes = [q for q in external if q not in internal and (q-1)%ell == 0]
    def image(y,q):
        return tuple(pow(z,(q-1)//(2*ell),q) for z in y)
    allowed = {q: {image((t,t+1,t+2),q) for t in range(1,q-2)} for q in primes}
    return any(all(image(y,q) in allowed[q] for q in primes)
               for y in product(*(residues(i) for i in range(3))))


def control():
    external = (7,11,13,19,31,37,41)
    checks = failed = real = 0
    spf = v.sieve(2002)
    for x in range(1,2001):
        supports = tuple(v.support(x+i,spf) for i in range(3))
        true = tuple(prod(v.sf(x+i,spf)) for i in range(3))
        for ell in (3,5):
            status,_ = mc.screen(supports,true,ell)
            assert not mc.rejected(status)
            real += 1
            if x > 100 or sum(map(len,supports)) > 5:
                continue
            for f in {true, (1,1,1), tuple(map(prod,supports)), tuple(
                    prod(s)//d for s,d in zip(supports,true))}:
                ok = brute(supports,f,ell,external)
                status,_ = mc.screen(supports,f,ell,external,budget=100000)
                assert status != 'budget' and ok == (status == 'possible'), (x,f,ell)
                failed += not ok
                checks += 1
    assert mc.screen(((2,),(3,),(2,)),(2,3,1),3,(7,),budget=0)[0] == "budget"
    print(real,"true tests retained,",checks,"Cartesian checks,",failed,"rejections")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    example()
    control()
