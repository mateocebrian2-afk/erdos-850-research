"""Finite part of DYADIC_REDUCTION.md. Python 3.9+, no libraries required."""
from collections import Counter
from math import gcd, prod
from pathlib import Path


def certificates():
    factors = {}
    primes = {2}
    for line in Path(__file__).with_name('dyadic_certificates.txt').read_text().splitlines():
        tag, *items = line.split()
        n, g, *fac = map(int, items)
        if tag == 'P':
            assert n > 2 and n not in primes and 1 < g < n
            assert set(fac) <= primes and prod(fac) == n-1
            assert pow(g, n-1, n) == 1
            for q in set(fac):
                assert gcd(pow(g, (n-1)//q, n)-1, n) == 1
            primes.add(n)
        else:
            assert tag == 'F' and (n, g) not in factors
            factors[n, g] = fac
    assert set(factors) == {(m, sig) for m in range(1, 100) for sig in (-1, 1)}
    for (m, sig), fac in factors.items():
        assert prod(fac) == 2**m+sig and set(fac) <= primes
    print('Certified primes including 2:', len(primes), 'complete factorizations:', len(factors))
    return factors


def high_exponents(p, target):
    # At modulus 2^i retain residues of t modulo the exact order of p.
    period, residues = 1, [0]
    for i in range(2, 256):
        mod = 1 << i
        if pow(p, period, mod) != 1:
            residues += [r+period for r in residues]
            period *= 2
            assert pow(p, period, mod) == 1
        residues = [r for r in residues if pow(p, r, mod) == target % mod]
        if not residues:
            return []
    assert period > 10**15
    return [t for t in residues if 0 < t < 10**15]


def check():
    factors = certificates()
    counts = Counter()
    for (m, sig), fac in factors.items():
        u = 2**m
        for p, power in Counter(fac).items():
            if sig > 0 and p**power == u+1:
                continue  # would leave the low endpoint quotient unsupported
            for h in range(1, power+1):
                k = p**h
                if sig < 0 and (u-1) % (k*k):
                    continue
                counts['parameter sets'] += 1
                for t in high_exponents(p, 1+sig*u):
                    counts['small representatives'] += 1
                    # The target is strictly below the required value.
                    assert t <= 2*h or (t <= 100 and p**t == 1+sig*u)
                for c in range(1, 256):
                    z = (1 << c)*k
                    if sig < 0:
                        cases = [('middle', 1+u*(z*z-1))]
                    else:
                        cases = []
                        for e in (-1, 1):
                            w = (z+e)*(z//2+e)
                            cases.append(('adjacent c<s+1', 1+u*w))
                            if c >= m+2:
                                cases.append(('adjacent c>s+1', u+w))
                    for name, value in cases:
                        counts[name] += 1
                        assert value > k*k
                        while value % p == 0:
                            value //= p
                        assert value != 1, (m, sig, p, h, c, name)
    for name in sorted(counts):
        print(name, counts[name])
    print('All noncritical cases excluded.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
