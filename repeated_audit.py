"""Verify the finite exclusion at 650 using the height audit of PR 31."""
from collections import Counter
from math import gcd
from sys import argv
from audit_short import height, read, ceillog

if not __debug__:
    raise RuntimeError("Enable assertions")


def tuples():
    for T in range(8, 650, 2):
        for R in range(2, 650, 2):
            h = gcd(T, R)
            i, j = T//h, R//h
            if (i*j)%2 == 0 or T*j >= 650:
                continue
            for b in range(1, 650, 2):
                if 3*b*i >= 650-T*j:
                    break
                a, rem = divmod(650-T*j-3*b*i, j)
                if rem or gcd(a, T) != 1 or gcd(b, R) != 1 or T <= 6*a:
                    continue
                # Check the two required primes individually.
                if all(i*j % p and (p-1)//gcd(p-1,h)%2 == 0
                       and (650//gcd(650,h*b))%p == 0 for p in (5,13)):
                    yield 650, h, i, j, a, b, height(T, R, a, b)


def initial(row):
    W, h, i, j, a, b, H = row
    R, beta, v = h*j, b*i, b+h*j
    lower = max(7**(h*i//2), 7**a*3**v)
    assert h%4 == 2 and R*beta%25 and W == 650
    pd = 25 if beta%5 else 5
    pc = 1 if R%5 else 5
    assert pd > pc
    # Raw digit trials, without dividing a derivative or using Newton steps.
    def first(u, q):
        big = 25*pd*q
        return pow(1+pd*u, W-beta, big) == pow(1-pd*u, beta, big)

    def second(B, u, q):
        return (pow(B,R,pc*q)*(1+pd*u)**2+1-pd*u)%(pc*q) == 0

    q = 5
    u, = [z for z in range(1,5) if first(z,q)]
    assert [z for z in range(1,5) if second(z,u,q)] == [2,3]
    B = 2
    for level in range(1,33):
        if lower >= 3*W*q:
            lower = max(lower, min(B, q-B)**v)
        if level == 32:
            break
        u, = [x for x in range(u, 5*q, q) if first(x,5*q)]
        B, = [x for x in range(B, 5*q, q) if second(x,u,5*q)]
        q *= 5
    assert lower >= 3*W*5**64


if __name__ == "__main__":
    primes = [n for n in range(5, 681, 4) if all(n%k for k in range(2, n))]
    viable = [w for w in range(650, 681, 2) if sum(w%p == 0 for p in primes) >= 2]
    assert viable == [650, 680]
    print("Two distinct primes 1 mod 4 in [650,680]:", viable)
    inputs, first, second = (read(x) for x in argv[1:])
    assert inputs == sorted(tuples())
    assert first == second and inputs == [x[:7] for x in first]
    classes = Counter()
    checks = Counter()
    for row, output in zip(inputs, first):
        initial(row)
        W, h, i, j, a, b, H, end, count, residue = output
        assert end >= 64 and 4*(end-16) >= H
        assert count == ceillog(end)-5 and 0 <= residue < 1000000007
        key = (int(b%5 == 0), int(h%5 == 0))
        classes[key] += 1
        checks[key] += count
    for key in sorted(classes):
        print("(g,c)", key, "tuples", classes[key], "checks", checks[key])
    print("Total tuples", len(inputs))
    print("Maximum H", max(row[6] for row in first))
    print("Maximum precision", max(row[7] for row in first))
    print("Checks per implementation", sum(checks.values()))
    print("All tuples excluded")
