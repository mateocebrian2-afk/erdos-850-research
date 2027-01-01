#!/usr/bin/env python3
"""Independent CRT and cofactor check for E = 4, using Python integers."""
from itertools import product
from math import prod

C = 7_573_500
A, B, D = 4**16, 4**3, 3**10
BOUND = C*4**3
DEPTH = BOUND**2 // (A*D) + 1


def support(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        yield n


def smooth(primes, hi):
    """Enumerate positive integers up to hi supported on these primes."""
    if not primes:
        if hi:
            yield 1
        return
    p, tail = primes[0], primes[1:]
    power = 1
    while power <= hi:
        for rest in smooth(tail, hi//power):
            yield power*rest
        power *= p


def check():
    # At the oriented endpoint divisible by 3, the normalized equation
    # modulo 9 implies 3 | a and 3 does not divide k.
    residues = [(a, k) for a, k in product(range(9), repeat=2)
                if (16-4*(k**3*(3*a-1)+12*k*k)) % 9 == 0]
    if not residues or any(a % 3 or not k % 3 for a, k in residues):
        raise ArithmeticError("Unexpected local residue")
    indexed = tested = pairs = 0
    distinct = set()
    for i, j in product(range(3), repeat=2):
        residue = (i-j)*pow(A, -1, D) % D
        for n in range(DEPTH):
            k = residue + D*n
            v = A*k
            if (v-i+j) % D:
                raise ArithmeticError("Incorrect CRT representative")
            indexed += 1
            if v+1 < 2**54:
                continue
            # As in Lean, keep the full last interval even above BOUND**2.
            tested += 1
            distinct.add(k)
            ps = tuple(support(k))
            radical = prod(ps)
            for z in smooth(ps, BOUND//(B*radical)):
                u = B*radical*z
                if u+1 < 2**27:
                    continue
                pairs += 1
                for d in (-1, 1):
                    if 4*(u+d)**5 % (v+d) == 0:
                        raise ArithmeticError(f"Possible neighbor at {u=}, {v=}, {d=}")
    print(f"E=4   CRT classes={len(set((i-j) % D for i,j in product(range(3), repeat=2)))}"
          f"   ordered positions=9   depth={DEPTH}")
    print(f"PASS  indexed={indexed}  tested={tested}  distinct k={len(distinct)}"
          f"  indexed pairs={pairs}  neighbor tests={2*pairs}  survivors=0")


if __name__ == '__main__':
    check()
