"""Verify CENTRAL_H.md using only Python 3 standard library integer arithmetic."""
from collections import defaultdict
from fractions import Fraction
from math import comb, gcd
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [('3/2',4),('9/5',11),('2',19),('9/4',37),('7/3',51)]


def read(name):
    return json.loads(Path(__file__).with_name(name).read_text())


def check_b(terms,n):
    # Repeated monic division in Y by Y^2-6XY+12X^2+2 at Z=1.
    # Remainder number r must be divisible by X^(3(n-r)).
    poly = defaultdict(int,{(i,j):c for i,j,c in terms})
    for r in range(n):
        quotient = defaultdict(int)
        for j in range(max((j for i,j in poly),default=0),1,-1):
            for i,k in list(poly):
                if k!=j:
                    continue
                z = poly.pop((i,j))
                if not z:
                    continue
                quotient[i,j-2] += z
                poly[i+1,j-1] += 6*z
                poly[i+2,j-2] -= 12*z
                poly[i,j-2] -= 2*z
        assert all(not c or (j<2 and i>=3*(n-r)) for (i,j),c in poly.items())
        poly = quotient


def check_f(terms,m):
    # Divide the Y^j coefficient exactly by (2X^2+1)^(3(m-j)).
    for j in range(m):
        p = {i:c for i,k,c in terms if j==k}
        for _ in range(3*(m-j)):
            q = {}
            for i in range(max(p,default=0),1,-1):
                c = p.pop(i,0)
                assert c%2==0
                q[i-2] = c//2
                p[i-2] = p.get(i-2,0)-c//2
            assert not any(p.values())
            p = q


def verify_poly(n,m,l,terms):
    assert all(type(u)==int and u>=0 for u in (n,m,l))
    assert terms and all(type(i)==type(j)==type(c)==int and i>=0 and j>=0 and c
                         for i,j,c in terms)
    assert len({(i,j) for i,j,c in terms})==len(terms)
    W = max(i+3*j for i,j,c in terms)
    vanish = defaultdict(int)
    witness = 0
    slopes = []
    for i,j,c in terms:
        assert (W-i-3*j)%2==0
        k = (W-i-3*j)//2
        # Expand Y = 4X^3 + ZT. Key by the powers of X,Z,T.
        for r in range(min(j+1,l-k)):
            vanish[i+3*(j-r),k+r,r] += c*comb(j,r)*4**(j-r)
        if j==m:
            witness += c*(-2)**k
        slopes.append((3*n-i,m-j,l-k))
    assert not any(vanish.values())
    check_b(terms,n)
    check_f(terms,m)
    assert witness
    odd = abs(witness)
    odd //= odd & -odd
    cost = sum(abs(c) for i,j,c in terms).bit_length()+4*m+l
    return slopes,cost,odd


def region(cap,H,node,vertices,scale,db,used):
    if isinstance(node,dict):
        assert set(node)=={'split'} and len(node['split'])==4
        A,B,C = vertices
        def add(P,Q):
            return (P[0]+Q[0],P[1]+Q[1])
        E,F,G = add(A,B),add(B,C),add(C,A)
        children = [(add(A,A),E,G),(E,add(B,B),F),(G,F,add(C,C)),(E,F,G)]
        return sum(region(cap,H,s,tri,2*scale,db,used)
                   for s,tri in zip(node['split'],children))
    assert isinstance(node,list) and node
    g = 0
    for idx in node:
        assert type(idx)==int
        slopes,cost,odd = db[idx]
        g = gcd(g,odd)
        used.add(idx)
        for x,y in vertices:
            diff = cap.numerator*scale//cap.denominator-x-2*y
            assert diff>=0
            assert H*min(i*scale+j*x+k*y for i,j,k in slopes)>cost*diff
    assert 0<g<=100000
    return 1


def main():
    db = {}
    count = 0
    for part in range(3):
        for idx,n,m,l,terms in read(f'central_h_{part}.json'):
            assert type(idx)==int and idx not in db
            db[idx] = verify_poly(n,m,l,terms)
            count += len(terms)
    print(len(db),'polynomials with',count,'nonzero terms')
    groups = read('central_h_regions.json')
    assert [(a,b) for a,b,c in groups]==CASES
    used = set()
    for label,H,tree in groups:
        cap = Fraction(label)
        w = cap.numerator
        scale = 2*cap.denominator
        cells = region(cap,H,tree,[(0,0),(2*w,0),(0,w)],scale,db,used)
        print('lambda',label,'H',H,'triangles',cells)
    assert used==set(db)
    print('All orders, witnesses and triangle bounds verified.')


if __name__=='__main__':
    main()
