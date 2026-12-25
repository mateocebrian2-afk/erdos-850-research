"""Verify both cyclotomic exclusions. Python 3.9+, standard library only."""
import json
from collections import defaultdict
from fractions import Fraction as Q
from math import ceil, comb
from pathlib import Path

PHI = {3: [1,1,1], 5: [1,1,1,1,1], 15: [1,-1,0,1,-1,1,0,-1,1]}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def product(f, g):
    a = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            a[i+j] += x*y
    return a


def divide(f, g):
    """Exact division by a monic polynomial, ascending coefficient lists."""
    a = f[:]
    q = [0] * max(0, len(f) - len(g) + 1)
    for i in reversed(range(len(q))):
        q[i] = a[i+len(g)-1]
        for j, x in enumerate(g):
            a[i+j] -= q[i]*x
    require(not any(a), 'nonzero cyclotomic remainder')
    return q


def charts(poly, phi, n, m, D, num, den, unit, w):
    require(poly and all(len(row) == 4 and all(type(x) is int for x in row)
                         and min(row[:3]) >= 0 and row[2] < D and row[3]
                         for row in poly), 'bad polynomial')
    require(len(set(tuple(row[:3]) for row in poly)) == len(poly), 'duplicate')
    I = max(i for i,j,r,c in poly)
    J = max(j for i,j,r,c in poly)
    # Expand A as (X^D-2+S)^i (X^D-S)^(I+j-i) X^r.
    A = [[0]*(D*(I+J+1)) for _ in range((n+num-1)//num)]
    B = defaultdict(int)
    for i,j,r,c in poly:
        s = I+j-i
        for k, row in enumerate(A):
            for u in range(max(0,k-s), min(k,i)+1):
                v = k-u
                factor = c*comb(i,u)*comb(s,v)*(-1)**v
                for l in range(i-u+1):
                    row[r+D*(l+s-v)] += factor*comb(i-u,l)*(-2)**(i-u-l)
        # Expand B as (1-2T)^i (1-T)^(J-j) (X^D-1)^j X^r.
        for l in range(j+1):
            e = r+D*l
            if unit*e >= m:
                break
            factor = c*comb(j,l)*(-1)**(j-l)
            for u in range(i+1):
                for v in range(J-j+1):
                    if w*(u+v)+unit*e >= m:
                        break
                    B[u+v,e] += factor*comb(i,u)*(-2)**u*comb(J-j,v)*(-1)**v
    for k, row in enumerate(A):
        for _ in range((n-num*k+den-1)//den):
            row = divide(row, phi)
    require(not any(B.values()), 'low-weight term on q side')


def bound(poly, W, endpoint, bits, D):
    t = Q(endpoint,100000)
    total = Q(0)
    for i,j,r,c in poly:
        delta = i*t+j*(1-t)+Q(r,D)-W
        require(delta < 0, 'nonnegative exponent')
        total += abs(c)*Q(2)**ceil(bits*delta+Q(51,50)*W)
    require(total < 1, 'insufficient archimedean bound')
    return total


def separate(polys, ell, D):
    count = 0
    for x in range(1,ell):
        U = pow(x,D,ell)
        for h in range(ell):
            if (U-h) % ell == 0:
                continue
            for z in range(ell):
                if ((z+1)*h+2-2*U) % ell:
                    continue
                count += 1
                require(any(sum(c*pow(z,i,ell)*pow(h,j,ell)*pow(x,r,ell)
                                for i,j,r,c in f) % ell for f in polys),
                        ('common zero',ell,x,h,z))
    return count


def verify(D):
    rows = json.loads(Path(__file__).with_name(f'cyclotomic_{D}.json').read_text())
    if D == 15:
        phi = PHI
        a = [-1,1]
        for g in phi.values():
            a = product(a,g)
        start, stop, bits = 44000, 55000, 920
        weights = (23,3,1,2)
    else:
        require(D == 2, "degree")
        phi = {1:[-1,1]}
        a = product(phi[1],[1,1])
        start, stop, bits = 29000, 90000, 644
        weights = (31,4,31,8)
    require(a == [-1]+[0]*(D-1)+[1], 'factorization')
    ends = dict.fromkeys(phi,start)
    print('D d lo hi primes n m polys triples bound_at_most')
    for d,lo,hi,mods,n,m,polys in rows:
        require(all(type(k) is int for k in (d,lo,hi,n,m)) and
                d in ends and ends[d] == lo < hi <= stop and
                min(n,m) > 0 and polys, 'row or coverage')
        if D == 15:
            require(type(mods) is int and mods in (3,5,11), 'bad prime')
            mods = [mods]
            W = Q(n,23)+Q(m,15)
        else:
            require(all(type(k) is int and k in (3,5,7,11,13,17,19) for k in mods)
                    and (mods == [3] or len(set(mods)) == 3), 'bad primes')
            W = Q(2*n+m,62)
        ends[d] = hi
        for f in polys:
            charts(f,phi[d],n,m,D,*weights)
        peak = max(bound(f,W,t,bits,D) for f in polys for t in (lo,hi))
        e = peak.numerator.bit_length()-peak.denominator.bit_length()
        e += int(Q(2)**e < peak)
        require(peak <= Q(2)**e, 'rounding')
        count = sum(separate(polys,ell,D) for ell in mods)
        print(D,d,lo,hi,mods,n,m,len(polys),count,f'2^{e}')
    require(set(ends.values()) == {stop}, 'incomplete cover')
    print('verified',len(rows),'rows and',sum(len(r[-1]) for r in rows),'polynomials')


if __name__ == '__main__':
    verify(15)
    verify(2)
