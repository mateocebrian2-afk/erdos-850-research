"""Check J < 18 in the endpoint case s=3 of DYADIC_EXTENSION.md."""
from math import prod

def factors(x):
    ps = []
    i = 3
    while i*i <= x:
        if x%i == 0:
            ps.append(i)
            while x%i == 0:
                x //= i
        i += 2
    if x > 1:
        ps.append(x)
    return ps

def kernels(ps):
    for i in range(1, 1 << len(ps)):
        f = [u for j,u in enumerate(ps) if i>>j & 1]
        if prod(f)%8 == 1:
            yield f

def good(a,b):
    return all(pow(prod(a),(l-1)//2,l)==1 for l in b)

def coset(ps,k,l):
    vals = {prod(k)%l}
    for p in ps:
        for x in list(vals):
            y = x*p*p%l
            while y not in vals:
                vals.add(y)
                y = y*p*p%l
    return vals

def eliminate(j,ps,ns,a,b):
    for l in range(3, 38, 2):
        if l in ps or l in ns or l%64 == 1 or factors(l) != [l]:
            continue
        t = {pow(2, 2*j*i, l) for i in range(l-1)}
        A = coset(ps,a,l)
        B = coset(ns,b,l)
        if not any((1+z*q*(z+1))%l in A and (1+z*q*(z-1))%l in B
                   and (1+q*(z*z-1))%l in t
                   for z in range(1,l) for q in range(1,l)):
            return l
    return None

for j in range(1, 18):
    if j%4 == 0:
        continue
    ps,ns = factors(2**j-1),factors(2**j+1)
    pairs = [(a,b) for a in kernels(ps) for b in kernels(ns) if good(a,b) and good(b,a)]
    certificates = [eliminate(j,ps,ns,a,b) for a,b in pairs]
    if None in certificates:
        raise ArithmeticError((j,pairs))
    print(j,ps,ns,len(pairs),certificates)
