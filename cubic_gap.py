"""Finite coefficient proof in CUBIC_GAP.md. No bound on y."""
from functools import lru_cache
from itertools import product, permutations
from math import gcd, prod
from collections import Counter

CAP = 1000
TESTS = (3, 5, 7, 11, 13, 19, 17, 31, 37, 43, 61, 73)


@lru_cache(None)
def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def triples(n):
    for a in divisors(n):
        for b in divisors(n//a):
            yield a, b, n//(a*b)


@lru_cache(None)
def primes(n):
    return tuple(p for p in divisors(n) if len(divisors(p)) == 2)


def shapes():
    # W_i divisible by P_i^2. The P_i are distinct and include 2.
    for P in permutations((2, 3, 5, 7, 11, 13), 3):
        if 2 not in P:
            continue
        i = P.index(2)
        e = 1 if i == 1 else 2
        for scale in range(1, (e**3*CAP-1)//prod(P)**2 + 1):
            for R in triples(scale):
                W = tuple(r*p*p for r, p in zip(R, P))
                # Exactly one factor 2 in the upper entry where 2 drops.
                if W[i] % 8 == 0:
                    continue
                if any(W[j] % 2 == 0 and (e == 1 or j == 1 or W[j] % 4 == 0)
                       for j in range(3) if j != i):
                    continue
                if any(gcd(W[j], W[k]) not in (1, 2)
                       for j in range(3) for k in range(j)):
                    continue
                if any(R[j] % P[j] == 0 for j in range(3)):
                    continue
                yield e, P, W


@lru_cache(None)
def powers(p, q):
    out = set()
    a = 1
    while a not in out:
        out.add(a)
        a = a*p % q
    return out


def coefficients():
    for e, P, W in shapes():
        for V in range(prod(W)//e**3 + 1, CAP+1):
            for A in triples(V):
                if gcd(A[0]*A[1], A[2]) != 1 or gcd(A[0], A[1]) != 1:
                    continue
                if any(gcd(a, w) != 1 for a, w in zip(A, W)):
                    continue
                if gcd(V, prod(W)) not in (1, 2, 4):
                    continue
                if (e == 2 and A[1] % 2 == 0) or (e == 1 and V % 2 == 0):
                    continue
                yield e, P, W, A


def at_drops(P, W, A):
    for j in range(3):
        for q in primes(W[j]):
            if q == 2:
                continue
            for i in range(3):
                if i != j and not any((A[i]*(i-j)**2 - W[i]*b**3) % q == 0
                                      for b in powers(P[i], q)):
                    return False
    return True


@lru_cache(None)
def possible(e, P, W, A, q):
    # W and A are reduced modulo q. The equations after cancelling g_i
    # remain necessary even when g_i vanishes modulo q.
    inv = pow(e, -1, q)
    ratio = [a*pow(w, -1, q) % q for a, w in zip(A, W)]
    roots = [[[] for _ in range(q)] for _ in range(3)]
    for i, t in enumerate(ratio):
        for z in range(q):
            if t or z == 0:
                roots[i][(t*z**3-i) % q].append(z)
    for y in range(q):
        for g in product(*(a[y] for a in roots)):
            if all((ratio[i]*g[i]**2 - inv*g[(i+1)%3]*g[(i+2)%3]) % q
                   in powers(P[i], q) for i in range(3)):
                return True
    return False


def main():
    rows = list(coefficients())
    print("Shapes", len(set(shapes())), "coefficient rows", len(rows))
    rows = [(e,P,W,A) for e,P,W,A in rows if at_drops(P,W,A)]
    print("After foreign tests at W:", len(rows), sorted(Counter(prod(w) for _,_,w,_ in rows).items()))
    for q in TESTS:
        assert primes(q) == (q,)
        rows = [(e,P,W,A) for e,P,W,A in rows if prod(W) % q == 0
                or possible(e, P, tuple(w % q for w in W), tuple(a % q for a in A), q)]
        print("After", q, len(rows))
    print("Last rows", rows)
    assert len(rows) == 2
    for e,P,W,A in rows:
        i = P.index(2)
        assert i in (0, 2) and A[i] == 19 and W[i] == 4
        assert A[1] == 13 and P[2-i] == 5
        # The same exponent of 2 must pass both foreign tests.
        assert not any((19*4 - 4*2**(3*k)) % 5 == 0 and
                       (19 - 4*2**(3*k)) % 13 == 0 for k in range(12))
    print("No rows left for V <=", CAP)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
