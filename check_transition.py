"""Close the range M < D^2 without Sections 5 and 6 of CUBIC_CHANGE."""
from math import isqrt

def bases():
    for p in range(2, 2**18+1):
        if any(p % u == 0 for u in range(2, isqrt(p)+1)):
            continue
        D = p
        while D <= 2**18:
            M = p
            while M < D*D:
                yield p, D, M
                M *= p
            D *= p


def check():
    params = roots = pairs = triples = 0
    for p, D, M in bases():
        params += 1
        Q = D*M
        cap = 8*M*Q//(Q-2)
        if D > 32:
            cap = isqrt(192*M//D)
        if D > 2**14:
            cap = min(cap, isqrt(isqrt(65536*M//(D*D))))
        for N in range(1,cap+1):
            for h in (1,2):
                g, rem = divmod(Q*N,h)
                if rem:
                    continue
                for delta in (N,-N):
                    disc = g*g + 4*(h*h*M*Q+delta)
                    r = isqrt(disc)
                    if r*r != disc or r<=g:
                        continue
                    roots += 1
                    for e in (-1,1):
                        m = (r-g)//2 if e*delta>0 else (r+g)//2
                        if m%p == 0:
                            continue
                        X = m*Q
                        Y = X*M*Q**3
                        xi, yi = X-e*h, Y-e*h
                        if yi%xi or pow(xi, yi.bit_length(), yi):
                            continue
                        pairs += 1
                        print("two positions", X,Y,xi,yi)
                        for j in range(3):
                            i = j-e*h
                            if not 0<=i<=2:
                                continue
                            u = 3-i-2*j
                            a, b = X+u, Y+u
                            if not pow(a,b.bit_length(),b) and not pow(b,a.bit_length(),a):
                                triples += 1
    print("parameters, positive roots, two supports, three supports:",params,roots,pairs,triples)
    if triples:
        raise ArithmeticError("unexpected triple")


if __name__=="__main__":
    check()
