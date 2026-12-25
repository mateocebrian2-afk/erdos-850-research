"""Verify all factor lists by Lucas' criterion, then check both orientations."""
from collections import Counter
from functools import lru_cache
import json
from math import gcd, prod
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("failed certificate or unexpected solution")


data = {int(k): v for k,v in json.loads(
    Path(__file__).with_name("dyadic_factors.json").read_text()).items()}


@lru_cache(None)
def prime(p):
    if p == 2:
        return
    check(p > 2 and p % 2 == 1)
    qs = factor_list(p-1)
    for a in range(2, min(p, 10001)):
        if pow(a,p-1,p) == 1 and all(pow(a,(p-1)//q,p) != 1 for q in set(qs)):
            return
    raise ArithmeticError(("no prime witness",p))


def factor_list(n):
    qs = data[n]
    check(n > 1 and all(2 <= q <= n for q in qs) and prod(qs) == n)
    for q in set(qs):
        prime(q)
    return qs


def divisors(n):
    vals = [1]
    for q,r in Counter(factor_list(n)).items():
        vals = [a*q**i for a in vals for i in range(r+1)]
    return vals


def same(x,y):
    g = gcd(x,y)
    return pow(g,x.bit_length(),x) == 0 and pow(g,y.bit_length(),y) == 0


def run():
    for n in data:
        factor_list(n)
    print("factor lists, distinct certified primes:",len(data),prime.cache_info().currsize)
    tests = integral = double = triple = 0
    for v in range(2,41):
        q = 2**(v-1)
        for a in range(4*(v-1),4*v):
            tests += 1
            r = 2**a
            for A in divisors(r-1):
                for e in (-1,1):
                    X = A+e
                    if X % (2*q) != q:
                        continue
                    integral += 1
                    Y = X*r
                    check((Y-e) % A == 0)
                    if not same(2*A,2*(Y-e)):
                        continue
                    double += 1
                    print("two supports",v,a,2*X,2*Y,e)
                    if same(2*X-e,2*Y-e):
                        triple += 1
    print("exponent pairs, integral, both supports, triples:",tests,integral,double,triple)
    check(triple == 0)


if __name__ == "__main__":
    run()
