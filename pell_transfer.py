"""Reproduce the Pell core exclusion and the infinite-family checks."""
from math import gcd, isqrt, prod
from collections import Counter
from subprocess import check_output
from concurrent.futures import ThreadPoolExecutor

K = dict(A=2,B=0,C=1)


def core(n):
    k, f = 1, 2
    while f*f <= n:
        if n%f == 0:
            e = 0
            while n%f == 0:
                e += 1
                n //= f
            k *= f if e%2 else f*f
        f += 1 if f == 2 else 2
    return k*n


def supported(n,d):
    while n > 1:
        g = gcd(n,d)
        if g == 1:
            return False
        n //= g
    return True


def run(rows, limit):
    assert len({(c,d) for c,d,b,y in rows}) == len(rows)
    direct = set()
    for v in range(2, isqrt(limit+2)+1):
        for c,y in (('A',v*v-1),('B',v*v-2),('C',2*v*v-2)):
            if y <= limit and core(y+K[c]) <= limit:
                direct.add((c,y))
    assert direct == {(c,y) for c,d,b,y in rows if y <= limit}
    print('Core limit',limit,'direct tags through limit',len(direct))
    print('Tagged starts',len(rows),'distinct starts',len({r[3] for r in rows}))
    counts = Counter()
    for c,d,b,y in rows:
        k = K[c]
        assert y > 0 and b >= 1 and 1 <= d <= limit
        assert d*b*b == y+k and core(d)==d and supported(b,d)
        square = y+(1 if c=='A' else 2)
        if c=='C':
            assert square%2==0
            square //= 2
        assert square==isqrt(square)**2
        if b == 1:
            counts['minimal'] += 1
            continue
        counts['nonminimal'] += 1
        # Both other terms have to be supported on 2*(b^2-a^2).
        other = prod(y+i for i in range(3) if i!=k)
        for a in range(1,b):
            if d*a*a<=k or not supported(a,d):
                continue
            counts['comparisons'] += 1
            assert supported(other,2*(b*b-a*a)) is False,(c,d,b,y,a)
    for c in K:
        data=[(y,d,b) for tag,d,b,y in rows if tag==c]
        print(c,len(data),'b>1',sum(b>1 for y,d,b in data),'max (y,D,b)',max(data))
    print(sorted(counts.items()))
    print('No smaller match with a square quotient at the designated term.')


def families():
    for tag,p,e0,c,h,m in [('A',13,4,1,-1,5),('B',7,10,1,2,11),('C',7,4,2,2,5)]:
        for j in range(1,11):
            b=p**(e0*j)
            assert b%m==1
            root=next(t for t in range(1,p) if (t*t-h)%p==0)
            z=p
            while z < p*b*b:
                root=next(t for t in range(root,root+p*z,z) if (t*t-h)%(z*p)==0)
                z*=p
            t=root+z
            if (t*t-h)%(z*p)==0:
                t+=z
            assert (t*t-h)%z==0 and (t*t-h)%(z*p)!=0
            for q,r in {'A':((3,0),(5,1)),'B':((3,1),(11,0)),'C':((3,0),(5,2))}[tag]:
                x = ((r*r-h)*pow(c*b*b,-1,q)-K[tag])%q
                assert (x+{('A',3):1,('A',5):0,('B',3):1,('B',11):2,
                           ('C',3):2,('C',5):0}[tag,q])%q==0
    print('Lifting and congruence checks passed for 30 prime powers.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    families()
    limit = 10**7
    workers = 7
    def scan(i):
        return check_output(['./slope_pell',str(limit),str(i),str(workers)],text=True)
    with ThreadPoolExecutor(workers) as pool:
        parts = list(pool.map(scan,range(workers)))
    rows = [(c,int(d),int(b),int(y)) for data in parts for c,d,b,y in
            (line.split() for line in data.splitlines())]
    for i, data in enumerate(parts):
        for line in data.splitlines():
            case, d, _, _ = line.split()
            assert (int(d)*(2 if case=='C' else 1)-2)%workers == i
    run(rows,limit)
    from pell_all import certify
    certify(rows)
