"""Cross-check CENTRAL_H.md by separate symbolic and integer calculations."""
from collections import defaultdict
from functools import lru_cache
import json
from math import comb, gcd
from pathlib import Path
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")


def formulas():
    a,b,g = sp.symbols("a b g")
    k = 2*(b*g-1)**3/(a*g-1)
    L = (k-2)/g
    d = (2*a-6*b-L)/g
    D = d*d*g/b**3
    F,G = 4*b**3+2*a*d,4*b**3-d*L
    S = (D+8)*b**3+6*b*d
    T = 2*b**2+d
    assert sp.cancel(F+G-S)==0
    assert sp.cancel(F*G-2*T**3)==0
    for f in [F,G]:
        Q = f**2-6*d*b*f+12*d**2*b**2+2*d**3
        assert sp.cancel(Q-b**3*((D+8)*f-16*b**3-24*d*b))==0
    assert 4*6**2*200**3 < 4*(100000-2*200**2)**2
    assert 6**2*100**2 < 43**2*201 and 2*243**3 < 32*100**3
    assert 6*56==7*48
    print("Sum, product, both quotient identities and size constants OK")


@lru_cache(None)
def power(j):
    # Express Y^j in X, Q and a remainder of degree at most one in Y.
    if j==0:
        return {(0,0,0):1}
    ret = defaultdict(int)
    for (i,u,v),c in power(j-1).items():
        if v==0:
            ret[i,u,1] += c
        else:
            ret[i,u+1,0] += c
            ret[i+1,u,1] += 6*c
            ret[i+2,u,0] -= 12*c
            ret[i,u,0] -= 2*c
    return dict(ret)


def orders(n,m,l,P):
    W = max(i+3*j for i,j,c in P)
    R,S,T = defaultdict(int),defaultdict(int),defaultdict(int)
    value = 0
    coefficients = []
    for i,j,c in P:
        k,rem = divmod(W-i-3*j,2)
        assert not rem
        for (u,r,v),z in power(j).items():
            if i+u+3*r<3*n:
                R[i+u,r,v] += z*c
        # Derivatives in X^2 at -1/2, separately by parity.
        for r in range(min(i//2+1,3*(m-j))):
            S[j,i%2,r] += c*comb(i//2,r)*(-2)**(W-i//2)
        # Homogeneity leaves only one X power per pair (k,r).
        for r in range(min(j+1,l-k)):
            T[k,r] += c*comb(j,r)*4**(j-r)
        if j==m:
            value += c*(-2)**k
        coefficients.append((i,j,k))
    assert not any(R.values()) and not any(S.values()) and not any(T.values())
    assert value
    return n,m,l,coefficients,abs(value),sum(abs(c) for i,j,c in P)


def audit(node,cap,H,tri,data):
    if type(node)==list:
        w = 0
        for idx in node:
            n,m,l,terms,v,total = data[idx]
            w = gcd(w,v)
            for x,y in tri:
                scale = sp.ilcm(x.q,y.q,cap.q)
                X,Y,Z = int(scale*x),int(scale*y),int(scale*cap)
                lhs = H*(3*n*scale+m*X+l*Y)
                rhs = H*max(i*scale+j*X+k*Y for i,j,k in terms)
                assert lhs-rhs>(Z-X-2*Y)*(total.bit_length()+4*m+l)
        assert w>0
        while w%2==0:
            w//=2
        assert w<=100000
        return 1
    assert list(node)==['split'] and len(node['split'])==4
    mid = [tuple((a+b)/2 for a,b in zip(tri[i],tri[(i+1)%3])) for i in range(3)]
    pieces = [[tri[i],mid[i],mid[i-1]] for i in range(3)]
    # Match the order of the stored child triangles.
    pieces[1] = pieces[1][2:]+pieces[1][:2]
    pieces[2] = pieces[2][1:]+pieces[2][:1]
    pieces.append(mid)
    return sum(audit(child,cap,H,piece,data) for child,piece in zip(node['split'],pieces))


def read(name):
    return json.loads(Path(__file__).with_name(name).read_text())


if __name__=="__main__":
    formulas()
    data = {}
    for j in range(3):
        for i,n,m,l,P in read(f'central_h_{j}.json'):
            assert i not in data
            data[i] = orders(n,m,l,P)
    print(len(data),"polynomial checks OK")
    cases = read("central_h_regions.json")
    assert [(s,H) for s,H,_ in cases]==[("3/2",4),("9/5",11),("2",19),("9/4",37),("7/3",51)]
    for s,H,node in cases:
        cap = sp.Rational(s)
        zero = sp.Integer(0)
        checked = audit(node,cap,H,[(zero,zero),(cap,zero),(zero,cap/2)],data)
        print(s,H,checked,"OK")
