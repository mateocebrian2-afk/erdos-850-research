"""Audit the two passes reducing the height in the pair-excess calculation.

Python >= 3.10, standard library only. Run "python dual.py 24" for D = 24.
Optional further arguments: path to the height table, path to the JSONL file.
No lattice reduction, primality oracle, or floating point operations are used.
"""
from functools import lru_cache
from itertools import permutations
from math import gcd, prod
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime_divisors(x):
    answer = []
    t = 2
    while t*t <= x:
        if x % t == 0:
            answer.append(t)
            while x % t == 0:
                x //= t
        t += 1
    if x > 1:
        answer.append(x)
    return answer


def check_initial_bound(D):
    # Quadratic approximation and the degree-two Matveev estimate.
    assert D == 24
    assert 2*3*5*7*11*13 > 4096
    for r in range(1,6):
        num = 10*27*30**(r+4)*(r+1)**5*24**r
        den = r**r
        assert num + 28*den < (1 << 77)*den
    # log M < T log(12 log M), T < 2^77. Test at 2^85.
    assert 89*(1 << 77) < 1 << 85
    assert 192 << (2*D) < 1 << 64  # c_i = 1 or c_j = 1 would force M < 2^64
    assert ((1 << (D//2))+1) * (8 << D) < 1 << 64  # a_k > 1
    for H, B in ((1 << 86, 90), (16000, 16)):
        assert H + D < (1 << B)


@lru_cache(None)
def terms(n):
    return [(1 if sum(p[i] > p[j] for i in range(n) for j in range(i+1, n)) % 2 == 0 else -1, p)
            for p in permutations(range(n))]


def det(A):
    return sum(sign*prod(A[i][j] for i,j in enumerate(p)) for sign,p in terms(len(A)))


def dot(a,b):
    return sum(i*j for i,j in zip(a,b,strict=True))


@lru_cache(maxsize=20000)
def quotient(u, v, ell, r):
    # Work directly with the rational u/v using its modular inverse.
    m = ell**r
    power = (ell-1)*(m//ell)
    assert gcd(u*v, ell) == 1
    residue = (u*pow(v,-1,m*m)) % (m*m)
    value = pow(residue,power,m*m)
    assert value % m == 1
    return (value-1)//m


def audit_basis(B, r, ell, xs, A):
    n = len(xs)
    assert n > 0 and type(r) is int and r >= 2
    assert len(A) == n and all(len(row) == n and all(type(z) is int for z in row) for row in A)
    m = ell**r
    c = [quotient(u,v,ell,r) for u,v in xs]
    assert all(dot(c,row) % m == 0 for row in A)
    # A full-rank sublattice of the kernel of the same index is the kernel.
    assert abs(det(A))*gcd(m,*c) == m
    # Consecutive leading Gram determinants give squared lengths of the
    # orthogonalized rows. Every nonzero lattice vector has a last nonzero
    # integer coefficient and hence length at least that row's projected length.
    G = [[dot(x,y) for x in A] for y in A]
    previous = 1
    for h in range(1,n+1):
        vol = det([row[:h] for row in G[:h]])
        assert vol > previous*n*(1 << (2*B))
        previous = vol


def local_data(g, q, d, ell):
    # Return None when the prime cannot divide a_h.
    if (g % ell == 0) != (d % ell == 0):
        return None
    if ell == 2 and d == 2 and g % 4 == 0:
        return None
    # For ell=2, d=2, a_k must be odd or the shifted entry has valuation one.
    ps = [p for p in prime_divisors(g) if p != q and p != ell]
    u,v = g,d
    for p in ps:
        while u % p == 0:
            u //= p
        while v % p == 0:
            v //= p
    common = gcd(u,v)
    u,v = u//common,v//common
    assert gcd(u*v,ell) == 1
    return [(p,1) for p in ps] + ([(u,v)] if u != v else []), bool(ps)


def bound_at(B,g,q,d,primes,C,cert):
    # Enumerate squarefree radicals <= C. For each one retain the maximum
    # contribution to a_h, whose primes are all primes of c_h.
    options = {1:1}
    for ell in primes:
        if ell > C:
            break
        data = local_data(g,q,d,ell)
        if data is None:
            continue
        xs, possible = data
        key = (B,g,q,d,ell)
        if not possible:
            # a_k > 1 is impossible if its entire support has been removed.
            assert key not in cert
            continue
        assert key in cert, ("missing basis",key)
        r,A = cert.pop(key)
        try:
            audit_basis(B,r,ell,xs,A)
        except AssertionError as error:
            raise AssertionError(("basis error",key,r,xs,A)) from error
        # Divisibility by ell^(r+1) after removing d would force a short
        # vector. We deliberately bound the full valuation of X_h here.
        cap = ell**(r + int(ell == 2 and d == 2))
        options.update({s*ell:w*cap for s,w in options.items() if s*ell <= C})
    return max(options.values())


def verify(D, table, filename):
    check_initial_bound(D)
    root = 1 << (D//2)
    primes = [x for x in range(2,2*root//6+1) if prime_divisors(x)==[x]]
    heights = {}
    for line in table.read_text().splitlines():
        g,q,H = map(int,line.split())
        assert (g,q) not in heights and 0 <= H <= 16000
        heights[g,q] = H
    cert = {}
    with filename.open() as f:
        for line in f:
            B,g,q,d,ell,r,A = json.loads(line)
            key = B,g,q,d,ell
            assert key not in cert and all(type(x) is int for x in key)
            cert[key] = r,A
    rows = len(cert)
    cases = len(heights)
    maxima = [0,0]
    for g in range(2,root):
        support = prime_divisors(g)
        if len(support) < 2:
            continue
        C = (2*root)//g
        for q in support:
            assert (g,q) in heights, ("missing height",g,q)
            H = heights.pop((g,q))
            for stage,(B,limit) in enumerate(((90,16000),(16,H))):
                U = max(bound_at(B,g,q,d,primes,C,cert) for d in (1,2))
                upper = (192 << (2*D))*C*U*U
                bits = (upper-1).bit_length()
                maxima[stage] = max(maxima[stage],bits)
                assert bits <= limit, (B,g,q,bits,limit)
    assert not cert and not heights, (len(cert),len(heights))
    print("D",D,"height rows",cases,"lattice rows",rows)
    print("Verified both height passes. Maximum required bits",*maxima)


if __name__ == "__main__":
    base = Path.cwd()
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 24,
           Path(sys.argv[2]) if len(sys.argv)>2 else base/"caps.txt",
           Path(sys.argv[3]) if len(sys.argv)>3 else base/"lattices.jsonl")
