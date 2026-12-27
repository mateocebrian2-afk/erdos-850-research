"""One-center certificate for Erdos #850. Run with Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

BOUND = 1024
MODULI = [1680*r for r in (1, 13, 17, 13*17, 11*31, 37,
                            19*13, 41, 53, 409, 241, 11*71, 13*127)]
primes = []


def factor(n):
    if n < 1:
        raise ArithmeticError(n)
    out = {}
    for p in primes:
        if n == 1:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out[p] = e
    if n != 1:
        raise ArithmeticError(("missing factor", n))
    return out


def certify_primes():
    data = Path(__file__).with_name("lower_primes.txt")
    for p in map(int, data.read_text().split()):
        if not primes:
            if p != 2:
                raise ArithmeticError("missing base prime")
        else:
            if p <= primes[-1]:
                raise ArithmeticError("unsorted table")
            for q in factor(p-1):
                for a in range(2, min(p, 1000)):
                    if (pow(a,p-1,p) == 1 and
                            gcd(pow(a,(p-1)//q,p)-1,p) == 1):
                        break
                else:
                    raise ArithmeticError(("failed prime certificate",p,q))
        primes.append(p)
    print("certified primes", len(primes), "largest", primes[-1])


@lru_cache(None)
def pell(D):
    """Least positive integer solution, first coordinate."""
    a0 = isqrt(D)
    if a0*a0 == D:
        raise ArithmeticError(("square", D))
    m, q, a = 0, 1, a0
    u0,u,v0,v = 0,1,1,0
    while True:
        u0,u,v0,v = u,a*u+u0,v,a*v+v0
        m = a*q-m
        q,rem = divmod(D-m*m,q)
        if rem or q < 1:
            raise ArithmeticError("continued fraction")
        if u*u-D*v*v == 1:
            return u
        a = (a0+m)//q


def centers():
    out = set()
    fields = 0
    for D in range(2, BOUND+1):
        if any(D % (p*p) == 0 for p in range(2,isqrt(D)+1)):
            continue
        fields += 1
        u = pell(D)
        out.add(u)
        if u % 2:
            out.update(((u-1)//2, (u+1)//2))
    ans = sorted(c for c in out if c >= 3)
    print("D <=", BOUND, "fields", fields, "centers", len(ans))
    print("largest listed center", ans[-1])
    return ans


def choices(n, factors, outside):
    # The prime-parity masks must be orthogonal to these Legendre rows.
    rows = [sum((pow(q,(p-1)//2,p) != 1) << j
                for j,q in enumerate(factors)) for p in outside if p != 2]
    result = []
    for mask in range(1 << len(factors)):
        if any(bin(row & mask).count("1") % 2 for row in rows):
            continue
        d = prod(q for j,(q,v) in enumerate(factors.items())
                 if (v ^ (mask >> j)) & 1)
        if any(pow(n*d,(p-1)//2,p) != 1 for p in outside if p != 2):
            raise ArithmeticError("Legendre row")
        result.append(d)
    return result


def residues(factors, d, modulus):
    # All exponents are positive. Starting with the least allowed ones,
    # adjoin any further even powers, also in noninvertible residue classes.
    start = prod(p if d % p == 0 else p*p for p in factors) % modulus
    out = {start}
    for p in factors:
        step = p*p % modulus
        for a in tuple(out):
            b = a*step % modulus
            while b not in out:
                out.add(b)
                b = b*step % modulus
    return out


def compatible(factors, d, modulus):
    left,middle,right = (residues(f,x,modulus) for f,x in zip(factors,d))
    return any((b-1) % modulus in left and (b+1) % modulus in right
               for b in middle)


def first_index(u, p):
    # Return a proved first appearance or zero if we do not find one.
    a,b = 1,u % p
    for t in range(1,65):
        if (b*b-1) % p == 0:
            return t
        a,b = b,(2*u*b-a) % p
    return 0


def witness(c, d, factors):
    # The pair minimizing D suffices in every remaining case.
    D,i,j = min((d[i]*d[j]//gcd(d[i],d[j])**2,i,j)
                for i,j in ((0,1),(0,2),(1,2)))
    u = pell(D)
    known = (2*c+i+j-2)//(j-i)
    R = known*known-1
    for p in [1]+sorted(set(factors[i]) | set(factors[j])):
        t = 1 if p == 1 else first_index(u,p)
        if not t:
            continue
        a,b = 1,u
        for _ in range(t):
            a,b = b,2*u*b-a
        rem = a*a-1
        while (g := gcd(rem,R)) > 1:
            rem //= g
        if rem > 1:
            print("  excluded", c, d, "D", D, "p", p, "t", t)
            return
    raise ArithmeticError(("unresolved",c,d))


def main():
    certify_primes()
    counts = Counter()
    final = []
    for c in centers():
        factors = [factor(c+h) for h in (-1,0,1)]
        all_p = set().union(*factors)
        choices_by_shift = [choices(c+i-1, f, all_p-set(f))
                            for i,f in enumerate(factors)]
        original = [prod(p for p,v in f.items() if v%2) for f in factors]
        for d in product(*choices_by_shift):
            counts["Legendre"] += 1
            if sum(a != b for a,b in zip(original,d)) < 2:
                continue
            counts["two changes"] += 1
            for modulus in MODULI:
                if not compatible(factors,d,modulus):
                    break
                counts[modulus] += 1
            else:
                final.append((c,d,factors))
    for stage in ["Legendre","two changes"] + MODULI:
        print("after", stage, "tuples", counts[stage])
    print("Pell obstructions", len(final), "at", len({c for c,d,f in final}), "centers")
    for args in final:
        witness(*args)
    print("remaining tuples 0")


if __name__ == "__main__":
    main()
