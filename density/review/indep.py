import sys
from itertools import combinations
def jacobi(a, n):
    a %= n; t = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: t = -t
        a %= n
    return t if n == 1 else 0
X = int(sys.argv[1])
N = X + 3
spf = list(range(N+1))
for i in range(2, int(N**0.5)+1):
    if spf[i] == i:
        for j in range(i*i, N+1, i):
            if spf[j] == j: spf[j] = i
def P(n):
    s = []
    while n > 1:
        p = spf[n]; s.append(p)
        while n % p == 0: n //= p
    return s
def E(n, others):
    cols = P(n)
    rows = [q for o in others for q in P(o) if q != 2]
    # d ranges over nonempty subsets; condition: product of Legendre symbols = 1 for all q
    sym = [[jacobi(p, q) for q in rows] for p in cols]
    for k in range(1, len(cols)+1):
        for S in combinations(range(len(cols)), k):
            ok = True
            for j in range(len(rows)):
                v = 1
                for s in S: v *= sym[s][j]
                if v != 1: ok = False; break
            if ok: return True
    return False
cnt = [0,0,0]; two = 0; chk = 1000
for x in range(1, X+1):
    f = [E(x, (x+1, x+2)), E(x+1, (x, x+2)), E(x+2, (x, x+1))]
    for i in range(3): cnt[i] += f[i]
    two += sum(f) >= 2
    if x == chk:
        print(x, *cnt, two); chk *= 10
