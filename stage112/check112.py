#!/usr/bin/env python3
"""Independent counts and a small literal replay without the C++ pair or power filters."""
from functools import lru_cache
from itertools import product
from math import gcd, prod, isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


@lru_cache(None)
def fac(n):
    assert n > 0
    f = {}
    i = 2
    while i*i <= n:
        if n % i == 0:
            f[i] = 0
            while n % i == 0:
                n //= i
                f[i] += 1
        i += 1
    if n > 1:
        f[n] = 1
    return f


@lru_cache(None)
def squares(m):
    return {i*i % m for i in range(m)}


def witnesses(u, v):
    for p, e in fac(abs(u-v)).items():
        m = 8 if p == 2 else p
        if e % 2 == 0 and u*((u-v)//p**e) % m in squares(m):
            yield p


def check_slow(H):
    trials = pairs = 0
    for v in range(2, H+1):
        for u in range(1, (v-1)//31 + 1):
            if gcd(u, v) != 1:
                continue
            for k in range(124, (4*v-1)//u + 1):
                if k < 1159 and k % 4:
                    continue
                trials += 1
                X = isqrt(k*(v-u)//(4*v-k*u))
                if X < 2 or (4*v-k*u)*X*X != k*(v-u):
                    continue
                Y, r = divmod(4*X**3, k)
                if r or Y <= X:
                    continue
                pairs += 1
                assert v*(Y-X) == u*(X**3-X)
                assert any(fac(X+i).keys() != fac(Y+i).keys() for i in (-1, 0, 1))
    print("Finite case", H, trials, pairs, "no matches")


def assignments(primes, targets):
    for dest in product(*targets):
        yield tuple(tuple(p for p, i in zip(primes, dest) if i == j) for j in range(3))


def patterns(u, v, good, use3):
    E, D = 2*u+v, abs(u-v)
    divisors = sorted(fac(E).keys() | fac(D).keys())
    places = [(-1,)+(0,2)*(E % p == 0)+(1,)*(D % p == 0) for p in divisors]
    for bases in assignments(divisors, places):
        if not all(bases) or not good.intersection(bases[1]):
            continue
        if not use3 and (bases[0] == (3,) or bases[2] == (3,)):
            continue
        for b in ([v, v//2] if v%2 == 0 else [v]):
            pp = [p**e for p,e in fac(b).items()]
            for split in assignments(pp, [(0, 1, 2)]*len(pp)):
                d = tuple(prod(w) for w in split)
                if all(gcd(d[i], prod(bases[i])) == 1 for i in range(3)):
                    yield d, bases


# Instead of reconstructing X from the endpoints, generate the allowed
# residues for each X,Y by solving the row equations directly.
def allowed(u, v, d, bases, p):
    w = tuple(v//di for di in d)
    ans = []
    for X in range(p):
        a = [(X+i)%p for i in (-1,0,1)]
        if any(a[i] and (p in bases[i] or d[i]%p == 0) for i in range(3)):
            continue
        z = [(u*a[(i+1)%3]*a[(i+2)%3]+v)%p for i in range(3)]
        if v%p:
            Y = X*z[1]*pow(v, -1, p) % p
        else:
            # Since v divides P, a root X of P modulo p is mandatory.
            # Equality of supports then fixes Y=X.
            if 0 not in a:
                continue
            Y = X
        b = [(Y+i)%p for i in (-1,0,1)]
        if any((a[i] == 0) != (b[i] == 0) for i in range(3)):
            continue
        row = []
        for i in range(3):
            if w[i]%p:
                t = z[i]*pow(w[i], -1, p)%p
            elif z[i]:
                break
            elif a[i]:
                t = b[i]*d[i]*pow(a[i], -1, p)%p
            else:
                t = None
            if t is not None and (a[i]*t-b[i]*d[i])%p:
                break
            row.append(t)
        if len(row) == 3:
            ans.append(tuple(row))
    return ans


def replay(u, v, d, bases):
    # No reflected-row shortcut. Search all positive representatives.
    rows = [(i,p) for i,base in enumerate(bases) for p in base]
    nodes = [(1,)*len(rows)]
    old = 1
    for t, primes in [(2,[2,3]),(4,[5]),(12,[7,13]),(60,[11,31,61]),
                      (180,[19,37,181]),(360,[41,73]),(720,[17,241])]:
        data = [(p,allowed(u,v,d,bases,p)) for p in primes]
        if any(not opts for _,opts in data):
            return False
        keep = []
        for node in nodes:
            for cand in product(*(range(r,t+1,old) for r in node)):
                for p, opts in data:
                    z = [1]*3
                    for e,(i,q) in zip(cand,rows):
                        z[i] = z[i]*pow(q,e,p)%p
                    if not any(all(r is None or r == a for r,a in zip(opt,z)) for opt in opts):
                        break
                else:
                    keep.append(cand)
        if not keep:
            return False
        nodes,old = keep,t
    return True


def check_fast(H, small=128):
    eligible = good_count = outer_count = tried = 0
    for u in range(1,H+1):
        for v in range(1,H+1):
            if u == v or gcd(u,v) > 1:
                continue
            eligible += 1
            good = set(witnesses(u,v))
            if not good:
                continue
            good_count += 1
            E = 2*u+v
            use3 = E%9 == 0 and (u*u-4*u*v)%729 in squares(729)
            if len(fac(E).keys()-({3} if not use3 else set())) < 2:
                continue
            outer_count += 1
            if max(u,v) <= small:
                for d,bases in patterns(u,v,good,use3):
                    tried += 1
                    assert not replay(u,v,d,bases), (u,v,d,bases)
    assert eligible == 2*sum(n*prod(p-1 for p in fac(n))//prod(fac(n)) for n in range(2,H+1))
    print("First filters", H, eligible, good_count, outer_count)
    print("Independent full replay", small, tried, "patterns, no survivors")


if __name__ == "__main__":
    check_fast(4096)
    check_slow(4096)
