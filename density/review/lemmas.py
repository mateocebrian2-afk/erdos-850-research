import random
from collections import defaultdict
N = 2*10**6+5
spf = list(range(N+1))
for i in range(2, int(N**0.5)+1):
    if spf[i] == i:
        for j in range(i*i, N+1, i):
            if spf[j] == j: spf[j] = i
def fac(n):
    f = {}
    while n > 1:
        p = spf[n]; f[p] = f.get(p,0)+1; n //= p
    return f
def rad(n):
    r=1
    for p in fac(n): r*=p
    return r
def sqf(f):
    s=1
    for p,e in f.items():
        if e%2: s*=p
    return s
def merge(a,b):
    c=dict(a)
    for p,e in b.items(): c[p]=c.get(p,0)+e
    return c
def leg(a,q): return 1 if pow(a%q,(q-1)//2,q)==1 else -1
LIM=10**6
# Two-term pairs: adjacent and gap 2
for gap in (1,2):
    groups=defaultdict(list)
    for x in range(1,LIM+1):
        groups[(rad(x),rad(x+gap))].append(x)
    pairs=[(g[i],g[j]) for g in groups.values() if len(g)>1 for i in range(len(g)) for j in range(i+1,len(g))]
    print("gap",gap,"pairs",len(pairs), pairs[:12])
    bad=0; bad12=0
    for x,y in pairs:
        s0=sqf(merge(fac(x),fac(y))); s1=sqf(merge(fac(x+gap),fac(y+gap)))
        if s0==s1: bad+=1; print("Lemma1.1 violation",x,y,s0)
        # Lemma 1.2 analog: s_t>1 -> (s_t/q)=1 for odd q | other term
        for (n,o,s) in ((x,x+gap,s0),(x+gap,x,s1)):
            if s>1:
                for q in fac(o):
                    if q>2 and leg(s,q)!=1: bad12+=1; print("Lemma1.2 violation",x,y,n,s,q)
    print("violations 1.1:",bad," 1.2:",bad12)
# M^2-1 collisions (prime set + squarefree part)
seen={}
coll=0
for M in range(2,LIM+1):
    f=merge(fac(M-1),fac(M+1))
    key=(tuple(sorted(f)),sqf(f))
    if key in seen: coll+=1; print("collision",seen[key],M)
    else: seen[key]=M
print("M^2-1 collisions up to",LIM,":",coll)
