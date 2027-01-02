"""Exact check of Stage109.checkThree109. Python 3, no dependencies.

For each eligible M, enumerate the positive X < 102000000 whose prime
factors all divide M-1. Filtering multiples of 3 then testing the lifted
congruence suffices. This check is separate from Lean's kernel.
"""


from math import gcd


def primes(n):
    """Trial division gives each prime divisor once."""
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def smooth(divisors, bound):
    """Unique factorization gives exactly these integers in [1, bound]."""
    if not divisors:
        yield 1
        return
    p, *rest = divisors
    v = 1
    while v <= bound:
        for t in smooth(rest, bound // v):
            yield v*t
        v *= p


def check():
    count = 0
    for m in range(10, 3538, 3):
        for X in smooth(list(primes(m-1)), 101999999):
            if X % 3:
                continue
            count += 1
            if (3*(X*X-1)-12*m-40*m*m) % (m**3) == 0:
                raise ArithmeticError((m, X))
    print("smooth multiples of 3:", count)
    print("after cubic congruence: 0")


def check_by_lifting():
    """Independent enumeration in reverse order, without factorization.

    Every solution modulo a*m reduces to a solution modulo a. Discarding
    a residue >= 102000000 is safe because lifting cannot decrease it.
    """
    count = 0
    for m in range(10, 3538, 3):
        rhs = 12*m + 40*m*m + 3
        a, roots = 1, [0]
        for _ in range(3):
            roots = [i for r in roots for i in range(r, min(102000000, m*a), a)
                     if (3*i*i - rhs) % (m*a) == 0]
            a *= m
        for r in roots:
            for X in range(r, 102000000, a):
                if X == 0 or X % 3:
                    continue
                count += 1
                rem = X
                while (g := gcd(rem, m - 1)) > 1:
                    rem //= g
                if rem == 1:
                    raise ArithmeticError((m, X))
    print("multiples of 3 satisfying the cubic congruence:", count)
    print("after support check: 0")


if __name__ == "__main__":
    check()
    check_by_lifting()
