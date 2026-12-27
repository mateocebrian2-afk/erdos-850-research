"""Stand-alone audit using only Python 3 standard library.
No resultant or numerical approximation. Run with assertions enabled.
"""

from fractions import Fraction as Q
from math import comb, gcd, isqrt
from pathlib import Path
from collections import defaultdict
import json

if not __debug__:
    raise RuntimeError("Enable assertions")


def shift(f, z):
    if not z:
        return f
    a = defaultdict(int)
    for (i, j), c in f.items():
        for u in range(i + 1):
            a[u, j] += c * comb(i, u) * z ** (i - u)
    b = defaultdict(int)
    for (u, j), c in a.items():
        if c:
            for v in range(j + 1):
                b[u, v] += c * comb(j, v) * z ** (j - v)
    return {k: c for k, c in b.items() if c}


def divide(f, d):
    # Lexicographic monic division in Z[X,Y].
    i, j = max(d)
    assert d[i, j] == 1 and i + j > 0
    rem = f.copy()
    q = {}
    while rem:
        a, b = max(rem)
        if a < i or b < j:
            return None
        c = rem[a, b]
        q[a - i, b - j] = c
        for (u, v), e in d.items():
            k = (a - i + u, b - j + v)
            rem[k] = rem.get(k, 0) - c * e
            if rem[k] == 0:
                del rem[k]
    return q


AUX = {(4, 0): 1, (1, 1): -2, (0, 2): 1}


def reduce_pair(f, g, pts):
    ds = [{k: 1, (0, 0): -z} for z in pts for k in [(1, 0), (0, 1)]]
    ds += [{(1, 0): 1, (0, 1): -1}, {(3, 0): 1, (0, 1): -1}, AUX]
    for d in ds:
        while True:
            x = divide(f, d)
            if not x:
                break
            y = divide(g, d)
            if not y:
                break
            f, g = x, y
    return f, g


def hull(p):
    pts = sorted((int(i), int(j), int(c)) for (i, j), c in p.items())
    a = []
    for i, j, c in pts:
        if a and a[-1][1] <= j:
            continue
        while len(a) >= 2 and (a[-1][0] - a[-2][0]) * (j - a[-1][1]) < (
            a[-1][1] - a[-2][1]
        ) * (i - a[-1][0]):
            a.pop()
        a.append((i, j, c))
    slopes = {}
    for (i, j, c), (k, l, d) in zip(a, a[1:]):
        t = Q(k - i, j - l)
        if t not in slopes:
            slopes[t] = [c]
        slopes[t] += [0] * (gcd(k - i, j - l) - 1) + [d]
    # Verify every proposed lower face directly against the full support.
    for t, b in slopes.items():
        m = min(i * t.denominator + j * t.numerator for i, j, c in pts)
        terms = sorted(
            (i, c) for i, j, c in pts if i * t.denominator + j * t.numerator == m
        )
        assert len(terms) >= 2
        assert [
            (terms[0][0] + k * t.numerator, c) for k, c in enumerate(b) if c
        ] == terms
    assert a[0][0] == min(i for i, j, c in pts) and a[-1][1] == min(
        j for i, j, c in pts
    )
    return [a[0][-1]] + [v[-1] for v in slopes.values()], slopes


def prep(f, g, pts):
    pairs = []
    for z in pts:
        a, r = hull(shift(f, z))
        b, s = hull(shift(g, z))
        pairs.append((a + b, [(r[t], s[t]) for t in set(r) & set(s)]))
    return pairs


def powmod(a, x, p):
    y = 0
    for c in reversed(a):
        y = (y * x + c) % p
    return y


def checkp(p, H):
    for corners, edges in H:
        if any(c % p == 0 for c in corners):
            return False
        for a, b in edges:
            if any(powmod(a, z, p) == powmod(b, z, p) == 0 for z in range(1, p)):
                return False
    return True


def grid(f, g, pts, p):
    allowed = [z for z in range(p) if z not in {v % p for v in pts}]
    polys = []
    for poly in (f, g):
        polys.append(
            ([(i, j, c % p) for (i, j), c in poly.items()], max(j for i, j in poly))
        )
    for x in allowed:
        rows = []
        for terms, m in polys:
            a = [0] * (m + 1)
            for i, j, c in terms:
                a[j] += c * pow(x, i, p)
            rows.append(a)
        for y in allowed:
            if powmod(rows[0], y, p) == 0 and powmod(rows[1], y, p) == 0:
                return False
    return True



pts=(-1,0,1)
if __name__=="__main__":
    eps=Q(1,2**30)
    assert (1-eps)/(1+eps)**2 > Q(3,4)
    assert 64*(1-2*Q(49,100)-Q(1,100))>Q(1,2)
    assert 64*Q(49,100)>30
    assert 1-256*eps>Q(1,2)
    assert Q(3,2)*(Q(1,2)+Q(1,100)+(1+Q(1,128))/64)<Q(789,1000)
    rows=json.loads(Path(__file__).with_name('intervals.json').read_text())
    left=[490,490]
    runs=0
    for l,h,(z,n,m,p,*terms) in rows:
        assert all(type(a)==int for a in (l,h,z,n,m,p))
        assert z in (0,1) and left[z]==l<h<=1000 and 1<=n==m<=100
        assert p>=5 and all(p%d for d in range(2,isqrt(p)+1))
        left[z]=h
        v=Q(n,2)
        assert v*(1+Q(2,3))<128
        pair=[]
        worst=Q(0)
        for t in terms:
            assert all(type(i)==type(j)==type(c)==int and min(i,j)>=0 and c for i,j,c in t)
            f={(i,j):c for i,j,c in t}
            assert len(f)==len(t)>0
            pair.append(f)
            for w in pts:
                for i,j in shift(f,w):
                    if w==z:assert i+2*j>=n
                    else:assert 6*i+2*j>=n
            for q in (Q(l,1000),Q(h,1000)):
                cost=Q(0)
                for (i,j),c in f.items():
                    gap=v*(Q(99,100)+2*q/3)-i*q-j
                    assert gap>0
                    cost+=Q(abs(c),1<<int(64*gap))
                value=cost*(1<<((n+1)//2+1))
                assert value<1
                worst=max(worst,value)
                runs+=1
        f,g=pair
        a,b=reduce_pair(f,g,pts)
        assert checkp(p,prep(a,b,pts)) and grid(a,b,pts,p)
        print('z',z,'q x 1000',l,h,'n',n,'prime',p,'ratio <=', (worst*10**9).__ceil__(),'/ 10^9')
    assert min(left)>=789
    print(len(rows),'records,',runs,'endpoint bounds, all passed')
