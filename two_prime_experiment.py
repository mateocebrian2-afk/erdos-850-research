"""Illustrative exact count, not a dependency of the analytic theorem."""
import argparse
from collections import Counter
from math import isqrt

def spf_sieve(n):
    spf = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if spf[p] == p:
            for j in range(p*p, n+1, p):
                if spf[j] == j:
                    spf[j] = p
    return spf

def factor(n, spf):
    ans = {}
    while n > 1:
        p = spf[n]
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        ans[p] = exponent
    return ans

def middle_witness(M, g, spf):
    D = M-g
    for p,e in factor(D, spf).items():
        if e % 2 or (p == 2 and g == 2):
            continue
        if p == 2:
            if (D//p**e)*pow(M, -1, 8) % 8 == 1:
                return True
        elif pow((D//p**e)*pow(M, -1, p) % p, (p-1)//2, p) == 1:
            return True
    return False

def run(lo, hi):
    spf = spf_sieve(2*hi+2)
    counts = Counter()
    examples = []
    for M in range(lo, hi+1):
        for g in (1, 2):
            E = 2*M+g
            if len(factor(E, spf)) != 2:
                continue
            counts[f"two_prime_g{g}"] += 1
            if middle_witness(M, g, spf):
                counts[f"also_middle_witness_g{g}"] += 1
                if len(examples) < 10:
                    examples.append((M,g,factor(E,spf),factor(M-g,spf)))
    print("M range:",lo,hi)
    print(dict(counts))
    print("Examples (M,g, factorization E, factorization M-g):", examples)
    if lo <= 1422 <= hi:
        assert factor(2845,spf) == {5:1,569:1}
        assert factor(1421,spf) == {7:2,29:1}
        assert middle_witness(1422,1,spf)
        print("Example M=1422,g=1: E=5*569, D=7^2*29; middle witness passes")
if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--lo", type=int, default=1001)
    parser.add_argument("--hi", type=int, default=100000)
    a=parser.parse_args()
    assert a.lo>=3 and a.hi>=a.lo
    run(a.lo,a.hi)
