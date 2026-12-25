"""Finite audit by descending degree and a short interval around each root."""
from math import isqrt


def root(r, b):
    if b == 1:
        return r
    if b == 2:
        return isqrt(r)
    t = 1 << ((r.bit_length()+b-1)//b)
    while True:
        u = ((b-1)*t + r//t**(b-1))//b
        if u >= t:
            assert t**b <= r < (t+1)**b
            return t
        t = u


def odd_primes(limit):
    sieve = bytearray([1])*limit
    for p in range(3, limit, 2):
        if sieve[p]:
            yield p
            if p*p < limit:
                sieve[p*p::p] = bytes((limit-1-p*p)//p+1)


def rows(bits, first, last):
    if first == 0:
        for a in range(1, bits):
            yield 2, 1 << a, bits-1
        return
    for a in range(first, last+1):
        for p in odd_primes(root((1 << bits)-1, a)+1):
            # For two odd bases we order by degree, so b <= a.
            yield p, p**a, a


def verify(bits, first, last):
    count = intervals = tests = survivors = 0
    for p, r, max_b in rows(bits, first, last):
        count += 1
        for b in range(1, max_b+1):
            if 3**b > 3*r:
                break
            intervals += 1
            floor = root(r, b)
            # q is odd and q | (r-1). Every candidate is within 6 of the root.
            for q in range(max(3,(floor-6)|1), floor+7, 2):
                if q == p or (r-1)%q:
                    continue
                u = q**b
                gap = abs(u-r)
                if gap < 2 or u >= 1 << bits:
                    continue
                tests += 1
                for d in (1, 2):
                    x_j, rem = divmod(d*(u-1),gap)
                    if rem or x_j % p:
                        continue
                    x_i, rem = divmod(d*(r-1),gap)
                    if not rem and x_i % q == 0:
                        print('unresolved',p,r,q,b,d)
                        survivors += 1
    print('bits',bits,'rows',count,'root intervals',intervals,
          'tests',tests,'survivors',survivors,flush=True)
    if survivors:
        raise ArithmeticError('unresolved candidate')


if __name__ == '__main__':
    verify(36, 2, 3)
    verify(60, 4, 5)
    verify(132, 6, 131)
    verify(360, 19, 359)
    verify(480, 0, 479)
