"""Direct controls for UNIT_GAP.md. No norm equation, descent or root search."""
from math import gcd


def bases(limit):
    marked = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if marked[p]:
            continue
        for j in range(p*p, limit + 1, p):
            marked[j] = 1
        q, v = p, 1
        while q <= limit:
            yield p, v, q
            q, v = q*p, v+1


def divisors(n):
    out = [1]
    d = 2
    while d*d <= n:
        if n % d == 0:
            power = 1
            prev = out[:]
            while n % d == 0:
                n //= d
                power *= d
                out.extend(a*power for a in prev)
        d += 1 if d == 2 else 2
    if n > 1:
        out += [a*n for a in out]
    return out


def same(a,b):
    g = gcd(a,b)
    return not pow(g, a.bit_length(), a) and not pow(g, b.bit_length(), b)


def check(limit):
    params = ints = double = triple = 0
    exceptional = []
    for p, v, q in bases(limit):
        for a in range(1,4*v):
            params += 1
            r = p**a
            for A in divisors(r-1):
                for e in (-1,1):
                    X = A+e
                    if X < 1 or X % q or (X//q) % p == 0:
                        continue
                    ints += 1
                    Y = r*X
                    assert (Y-e) % A == 0
                    if 3*v < a:
                        exceptional.append((p,v,a,X,A,(Y-e)//A))
                    for h in (1,2):
                        if not same(h*A, h*(Y-e)):
                            continue
                        for j in range(3):
                            i = j-e*h
                            x, y = h*X-j, h*Y-j
                            if x < 1 or i not in (0,1,2):
                                continue
                            double += 1
                            k = 3-i-j
                            if same(x+k, y+k):
                                print("triple", x,y,i,j)
                                triple += 1
    print("Q limit, parameters, integral pairs, double placements, triples:",
          limit,params,ints,double,triple)
    print("above 3v (p, v, a, X, A, U):", sorted(exceptional))
    assert not triple
    assert sorted(exceptional) == [(2,3,11,24,23,2137),(2,3,11,88,89,2025)]


if __name__ == "__main__":
    check(16384)
