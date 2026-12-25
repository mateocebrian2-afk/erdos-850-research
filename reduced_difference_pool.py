"""Exact inverse enumeration for #850 when one reduced difference is smooth.

No bounds on the starts or the exponents. A resource limit raises an error,
never an exclusion. Run with Python 3.10+ and assertions enabled.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod

def is_prime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))

def primes_through(n):
    return tuple(p for p in range(2,n+1) if is_prime(p))

def smooth(n, primes):
    assert n > 0
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1

def support_subset(n, b):
    """rad(n) divides b; no factorization of n or b."""
    assert n > 0 and b > 0
    return pow(b, n.bit_length(), n) == 0

def same_support(a, b):
    g = gcd(a, b)
    return support_subset(a, g) and support_subset(b, g)

def supports(n, pool):
    return tuple(p for p in pool if n % p == 0)

def subsets(pool):
    for k in range(len(pool)+1):
        yield from combinations(pool, k)

@lru_cache(maxsize=None)
def fundamental(d):
    """Fundamental positive solution by exact continued fractions."""
    a0 = isqrt(d)
    assert a0*a0 != d
    m, q, a = 0, 1, a0
    p0, p1, r0, r1 = 0, 1, 1, 0
    # The continued fraction repeats; period parity determines the solution.
    # Check only end of each period; avoids huge squares on every step.
    for step in range(1, 5_000_001):
        p0, p1 = p1, a*p1+p0
        r0, r1 = r1, a*r1+r0
        m = q*a-m
        q = (d-m*m)//q
        a = (a0+m)//q
        if q == 1 and step % 2 == 0:
            assert p1*p1-d*r1*r1 == 1
            return p1, r1
    raise RuntimeError(f"unresolved Pell coefficient {d}")

def mul(a, b, d, m):
    x,y = a
    z,w = b
    return ((x*z+d*y*w)%m, (x*w+y*z)%m)

def power(a, b, d, k, m):
    u = (1,0)
    v = (a%m,b%m)
    while k:
        if k&1:
            u = mul(u,v,d,m)
        k >>= 1
        if k:
            v = mul(v,v,d,m)
    return u

def rank(a, b, d, p):
    """First positive index with p|B_n; independent small-prime loop."""
    u = (1,0)
    v = (a%p,b%p)
    for k in range(1, p*p+1):
        u = mul(u,v,d,p)
        if u[1] == 0:
            return k
    raise RuntimeError("unit order was not found")

def centers(pool):
    """Every t>1 with rad(t*t-1) supported in pool."""
    pool = tuple(pool)
    assert pool and all(is_prime(p) for p in pool)
    assert len(set(pool)) == len(pool)
    out = set()
    counts = Counter()
    for ps in subsets(pool):
        if not ps:
            continue
        d = prod(ps)
        counts["squarefree"] += 1
        a,b = fundamental(d)
        if not smooth(b, pool):
            continue
        counts["viable"] += 1
        other = tuple(p for p in pool if p not in ps)
        required = tuple(p for p in other if b % p == 0)
        optional = tuple(p for p in other if b % p != 0)
        ranks = {p: rank(a,b,d,p) for p in optional}
        for extra in subsets(optional):
            cs = required+extra
            allowed = ps+cs
            k = lcm(*(ranks[p] for p in extra))
            counts["parity_patterns"] += 1
            if k == 1:
                t = a
            else:
                z = 1
                for p in allowed:
                    mod = p
                    while power(a,b,d,k,mod)[1] == 0:
                        z *= p
                        mod *= p
                w = 1+d*z*z
                t = isqrt(w)
                if t*t != w:
                    continue
            assert t > 1 and smooth(t*t-1, allowed)
            assert all((t*t-1)%p == 0 for p in allowed)
            assert t not in out
            out.add(t)
    return out, counts

def pairs_from_centers(xs, pool):
    table = defaultdict(list)
    for t in sorted(xs):
        for gap, z in ((2,t-1),(1,(t-1)//2)):
            if gap == 1 and t % 2 == 0:
                continue
            if z < 1:
                continue
            table[(gap,supports(z,pool),supports(z+gap,pool))].append(z)
    repeats = []
    matches = []
    for (gap,r,s), zs in sorted(table.items()):
        for a,b in combinations(zs,2):
            assert same_support(a,b) and same_support(a+gap,b+gap)
            repeats.append((gap,a,b))
            offsets = (1,) if gap == 2 else (-1,2)
            for i in offsets:
                if a+i < 1:
                    continue
                if same_support(a+i,b+i):
                    x,y = (a,b) if i>=0 else (a-1,b-1)
                    matches.append((x,y))
    return repeats, sorted(set(matches))

def direct_centers(pool):
    """Independent small-pool audit: fundamental for d=D*C^2 directly."""
    out=set()
    for ps in subsets(pool):
        if not ps:
            continue
        d=prod(ps)
        for cs in subsets(tuple(p for p in pool if p not in ps)):
            c=prod(cs)
            # independent direct CF on non-square d*c*c
            t,z=fundamental(d*c*c)
            if smooth(z,ps+cs):
                assert smooth(t*t-1,pool)
                out.add(t)
    return out

def audit():
    for top in (3,5,7,11):
        pool=primes_through(top)
        got,_=centers(pool)
        exact=direct_centers(pool)
        assert got == exact
        brute={t for t in range(2,100001) if smooth(t*t-1,pool)}
        assert brute == {t for t in got if t<=100000}
        print("audit",top,"centers",len(got),"direct Pell and brute agree")
    for a in range(1,200):
        for b in range(1,200):
            g=gcd(a,b)
            n=a
            while gcd(n,g)>1:
                n//=gcd(n,g)
            m=b
            while gcd(m,g)>1:
                m//=gcd(m,g)
            assert same_support(a,b) == (n==m==1)
    print("support tests",199**2,"passed")

def lehmer_centers(pool):
    """Alternative complete enumeration by the classical Lehmer index bound.

    See Najman, Large strings of consecutive smooth integers, Sec. 2.
    The same continued-fraction routine supplies the fundamental units;
    no parity-pattern/rank/modular reconstruction is used here.
    """
    out=set()
    limit=max(12, (max(pool)+1)//2)
    for ps in subsets(pool):
        if not ps:
            continue
        d=prod(ps)
        a,b=fundamental(d)
        if not smooth(b,pool):
            continue
        x,y=a,b
        for k in range(1,limit+1):
            if smooth(y,pool):
                assert x*x-d*y*y==1
                out.add(x)
            x,y=x*a+d*y*b,x*b+y*a
    return out

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("top",type=int,nargs="?")
    parser.add_argument("--pool",type=int,nargs="+")
    parser.add_argument("--audit",action="store_true")
    parser.add_argument("--lehmer-audit",action="store_true")
    args=parser.parse_args()
    if args.audit:
        audit()
    if (args.top is None) == (args.pool is None):
        parser.error("specify either top or --pool")
    pool=primes_through(args.top) if args.pool is None else tuple(sorted(set(args.pool)|{2}))
    xs,c=centers(pool)
    if args.lehmer_audit:
        assert xs == lehmer_centers(pool)
        print("Lehmer audit: identical complete center sets",len(xs))
    repeats,matches=pairs_from_centers(xs,pool)
    print("pool",pool,"product",prod(pool))
    print("counts",sorted(c.items()),"centers",len(xs),"largest",max(xs))
    print("repeated adjacent",sum(g==1 for g,a,b in repeats),
          "repeated gap two",sum(g==2 for g,a,b in repeats))
    print("repeat list",sorted(repeats))
    print("matches",matches)
    assert not matches

if __name__=="__main__":
    main()
