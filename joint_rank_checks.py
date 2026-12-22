"""Finite controls for JOINT_RANK.md. Run from the repository root."""
from fractions import Fraction
from itertools import product
from math import isqrt, prod

from density_checks import distance, primes_by_number


def constants():
    # log 1000 < 7 and sqrt(2) < 1.4143
    assert Fraction(27, 10)**7 > 1000
    s = Fraction(14143, 10000)
    assert s*s > 2
    for v in (0, Fraction(1, 1000)):
        a = Fraction(1, 2) - Fraction(3, 2)*v - 7*v
        b = 3 - s*(2+v) - 7*v
        assert a >= Fraction(49, 100) and b > Fraction(16, 100)
        print("v", v, "joint saving >=", a, "single saving >", b)


def check_weights():
    # Check all single-prime averages for a selection of m, including q | m.
    for q in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        for m, i, switch in product(range(1, 2*q+1), range(3), range(2)):
            j, k = [t for t in range(3) if t != i]
            for v in (0, Fraction(1, 1000)):
                total = 0
                for l in range(q):
                    n = m*l
                    w = Fraction(1, 2) if n % q == 0 else 1
                    for t, b in ((j, 2), (k, 1)):
                        h = i-t
                        if (n-h) % q == 0:
                            d = l if switch else m
                            w *= b if pow(d, (q-1)//2, q) == 1 else b*v
                    total += w
                if m % q == 0:
                    expect = Fraction(q, 2)
                else:
                    expect = q - Fraction(1, 2)
                    for t, b in ((j, 2), (k, 1)):
                        c = i-t if switch else 1
                        sign = 1 if pow(c*m, (q-1)//2, q) == 1 else -1
                        expect += Fraction(b, 2)*(1+v+(1-v)*sign)-1
                assert total == expect
    print("Local weighted identities passed")


def barrier():
    N = 1000000
    count = 0
    for u in range(73, isqrt(17*N+25)+1, 510):
        x, r = divmod(u*u-25, 17)
        assert not r and x % 2 == 0 and x % 5 == 2
        for n in (x+1, 2*(x+2)):
            assert isqrt(n)**2 != n
        for j in (1, 2):
            for t in range(3):
                if t == j:
                    continue
                n = x+t
                for q in range(2, isqrt(n)+1):
                    if n % q:
                        continue
                    if q > 2:
                        assert pow(j*(x+j), (q-1)//2, q) == 1
                    while n % q == 0:
                        n //= q
                if n > 2:
                    assert pow(j*(x+j), (n-1)//2, n) == 1
        count += 1
    assert {a+1 for a in range(5) if all((a+i) % 5 for i in range(3))} == {2, 3}
    assert {z*z % 5 for z in range(5)}.isdisjoint({2, 3})
    print("Barrier members through", N, count)


def counts():
    N = 100000
    table = primes_by_number(N+2)
    fail = [0]*4
    rescued = 0
    for x in range(1, N+1):
        S = table[x:x+3]
        singular = [i for i in range(3) if distance(x, i, S, False) == 0]
        fail[len(singular)] += 1
        if len(singular) == 2 and 1 in singular and x % 5 in (1, 2):
            # One possible improvement: is every nonzero middle kernel
            # vector ruled out by the extra character at 5?
            for bits in product((0, 1), repeat=len(S[1])):
                d = prod(p for p, bit in zip(S[1], bits) if bit)
                if d > 1 and all(pow(d, (q-1)//2, q) == 1
                                 for q in S[0]+S[2]+[5] if q > 2):
                    break
            else:
                rescued += 1
    assert sum(fail) == N and fail[0]+fail[1] == 71851
    print("Starts by number of singular matrices (0,1,2,3)", *fail)
    print("Additional starts certified by the middle row at 5", rescued)
    print("Certified after the extra row", fail[0]+fail[1]+rescued)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    constants()
    check_weights()
    barrier()
    counts()
