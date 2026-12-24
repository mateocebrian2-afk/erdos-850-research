"""Small exact tests of triangular elimination and the path bound."""
from fractions import Fraction as Q
from math import comb
from collections import defaultdict
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")


def check(t, a, v, r):
    d = t-a
    L = v*((t+a-1)//a)
    K = L*d//(t*v-r*d)
    scale = 2*d**(2*K)
    limit = 2**(4+K*(2*(d-1).bit_length()+9))

    @lru_cache(None)
    def terms(j):
        for_k = []
        for k in range(K+1):
            c = Q(1)
            if k:
                c = Q(j, k*d)
                for i in range(1, k):
                    c *= Q(j-a*k-i*d, d*i)
            q, rho = divmod(j-a*k, d)
            for s in range(k+1):
                val = c*comb(k,s)*Q(2)**(s-q)*(-1)**(k-s)
                if val:
                    for_k.append((rho, v*(q-k)+s*r, val))
        return for_k

    def add(image, j, ell, coeff):
        for rho, diff, val in terms(j):
            b = ell+diff
            if rho*v+d*b >= 0:
                image[rho,b] += val*coeff

    pivots = [(j,ell) for j in range(d) for ell in range(L+1) if j*v+ell*d <= L*d]
    pivots.sort(key=lambda pair: pair[0]*v+pair[1]*d, reverse=True)
    total = 0
    for j in range(d,t):
        for ell in range(L+1-(j*v+d-1)//d):
            form = {(j,ell):Q(1)}
            image = defaultdict(Q)
            add(image,j,ell,1)
            for key in pivots:
                if image.get(key):
                    form[key] = -image[key]
                    add(image,*key,form[key])
            assert all(b < 0 for (rho,b), z in image.items() if z)
            assert all((val*scale).denominator == 1 for val in [*form.values(), *image.values()])
            assert scale*(sum(map(abs,form.values()))+sum(map(abs,image.values()))) <= limit
            total += 1
    return total


cases = [(4,1,3,1), (6,1,5,2), (7,2,6,2), (9,2,8,3), (10,3,9,1), (14,3,11,5)]
print("Triangular constructions:", len(cases))
print("Scaled integral columns:", sum(check(*case) for case in cases))
