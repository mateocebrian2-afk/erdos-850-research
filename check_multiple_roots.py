"""Compare the general lift to exhaustive digit extensions in the y coordinate."""
from math import gcd
from multiple_roots import lift, parameters, band

if not __debug__:
    raise RuntimeError("Enable assertions")


def digit_lift(row,p,k,side):
    W, beta, s, g, c = parameters(row,p)
    h, i, j, a, b = row
    pd, pc = p**(s-g), p**c
    J = W-2*beta
    def equation(u,n):
        q = p**(s+s-g+n)
        return pow(1+pd*u,J,q)*pow(1+2*pd*u,beta,q) % q == 1
    u, = [r for r in range(1,p) if equation(r,1)]
    for n in range(2,k+1):
        u, = [u+t*p**(n-1) for t in range(p) if equation(u+t*p**(n-1),n)]
    x = 1+pd*u
    target = -x if side == "A" else -x*(1+2*pd*u)
    E = h*(i if side == "A" else j)
    roots = [r for r in range(1,p) if pow(r,h,p) == p-1]
    q = p
    for n in range(2,k+s-g-c+1):
        next_roots = []
        for r in roots:
            t, = [z for z in range(r,p*q,q) if pow(z,E,p*q*pc) == target % (p*q*pc)]
            next_roots.append(t)
        roots = next_roots
        q *= p
    return q, sorted(roots)


def example(p,s,g,c):
    # Synthetic local rows, not claimed integer matches.
    if c == 0:
        for j in range(1,100):
            b = p**g
            h = 2*j*p**s-1-3*b
            if h > 6 and h%4 == 2 and h%p and j%p and gcd(h,b) == 1:
                return h,1,1,1,b
    else:
        for j in range(1,100):
            h = 2*j*p**c
            for t in range(1,50):
                b, r = divmod(2*t*p**s-h-1,3)
                if h > 6 and h%4 == 2 and j%p and t%p and b > 0 and not r and gcd(h,b) == 1:
                    return h,1,1,1,b
    raise AssertionError((p,s,g,c))


rows = set()
for p in (5,13,17,29):
    for s in (1,2,3,5,9):
        for g,c in {(0,0),(s-1,0),(0,s-1),(0,s//2),(s//2,0)}:
            row = example(p,s,g,c)
            assert parameters(row,p)[2:] == (s,g,c)
            rows.add((p,row))
rows.update([(13,(18,1,1,1,37)),(5,(2,11,1,1,19)),(5,(2,37,7,3,1))])
rows.update([(17,(40,1,1,1,213)),(97,(16,1,1,1,59)),(41,(10,1,1,1,461))])
count = largest = 0
for p,row in sorted(rows):
    for side in ("A","B"):
        for k in (1,3,8):
            q,roots = lift(row,p,k,side)
            assert (q,roots) == digit_lift(row,p,k,side)
            largest = max(largest,len(roots))
            count += 1
print("Local rows",len(rows),"comparisons",count,"maximum branches",largest)
for row,primes in [((18,1,1,1,37),[5,13]),((2,37,7,3,1),[5,13]),
                   ((22,1,1,1,729),[5,13,17])]:
    h,i,j,a,b = row
    M = max(h*i//2,b+h*j)
    print("Band at 3^M",row,band(row,primes,3**M))
