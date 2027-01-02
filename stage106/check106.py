#!/usr/bin/env python3
"""Independent arithmetic checks. No test assumes the existence of a match."""
from math import gcd


def finite():
    first = second = 0
    for x in range(6, 63):
        for k in range(1, 7):
            first += 1
            u = k*(x+1)-1
            y, r = divmod(x**6, u)
            assert r or (y-x) % (x+2) or (x+2)**6 % (y+2) or x >= y
    for x in range(6, 200):
        for t in range(1, 69):
            second += 1
            assert 2*x**5 % (2+t*(x+1)*(x+2)) or 2*(x+2)**5 % (2+t*x*(x+1))
    print("Sixth powers. Small left coefficients:", first, "paired tests:", second)


def quartic():
    trials = applicable = 0
    for x in range(6, 1025):
        X = x+1
        H = x*(x+2)
        for k in range(1, 513):
            if k*H % 2:
                continue
            y = x+k*H//2
            if y % x or (y+2) % (x+2):
                continue
            trials += 1
            # Clear y(y+2), without imposing either upper divisibility.
            W = (x+2)**5*y-x**5*(y+2)-16*X*y*(y+2)
            assert W != 0
            assert 2*W == H*(16*X*y*(y+2)-k*((x+2)**4*y-x**4*(y+2)))
            assert W == H**2*(5*k*X**2+8*X-4*k**2*X-k)
            g = gcd(X, y+1)
            if g >= 6:
                applicable += 1
                d = 12 if g == 6 else g
                assert not k % d and not (16*X) % d
                assert 2*abs(W) < d*H*y*(y+2)
                assert x**4 % y or (x+2)**4 % (y+2)
    print("Fourth powers. Endpoint chains:", trials, "with center gcd >= 6:", applicable)


def powers():
    count = 0
    for x in range(6, 1001):
        X = x+1
        P = x*X*(x+2)
        for t in range(1, 257):
            y = x+t*P//2
            if y % x or (y+1) % X or (y+2) % (x+2):
                continue
            count += 1
            a, b, c = (y+i for i in range(3))
            u, v, w = a//x, b//X, c//(x+2)
            assert (2+2*t) % (gcd(u, y-x)*gcd(w, y-x)) == 0
            assert (t-2) % gcd(v, (y-x)**2) == 0
            assert x**6 % a or (x+2)**6 % c
            # Clear y(y+2) in the identity for the two sixth powers.
            lhs = 2*((x+2)**7*y - x**7*(y+2) - 64*X*y*(y+2))
            rhs = P*(8*(3*X**2+13)*y*(y+2)-t*((x+2)**6*y-x**6*(y+2)))
            assert lhs == rhs
    print("Three lower divisibilities. Multiplier identities:", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    finite()
    quartic()
    powers()
    print("PASS. Auxiliary identities and finite subcases only.")
