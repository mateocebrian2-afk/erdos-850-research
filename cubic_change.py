"""Finite check for CUBIC_CHANGE.md. Python 3.8+, no packages."""
from math import gcd, isqrt

def divisors(n):
    for a in range(1, isqrt(n) + 1):
        if n % a == 0:
            yield a
            if a*a != n:
                yield n // a

def supported(a, b):
    while a > 1:
        g = gcd(a, b)
        if g == 1:
            return False
        a //= g
    return True

def cases():
    for q in range(2, 145):
        for d in divisors(q*q):
            yield q, q**3 // d

def check():
    count = [0]*4
    for q, r in cases():
        count[0] += 1
        for j in range(3):
            for i in range(3):
                if i == j:
                    continue
                for a in divisors(abs(j-i)*(r-1)):
                    x = a-i
                    if x < 1 or (x+j) % q:
                        continue
                    y = r*(x+j)-j
                    count[1] += 1
                    if not supported(y+i, a):
                        continue
                    count[2] += 1
                    k = 3-i-j
                    if supported(y+k, x+k) and supported(x+k, y+k):
                        count[3] += 1
                        print("survivor", q, r, i, j, x, y)
    print("parameters, integral, two supports, three supports:", *count)
    if count[3]:
        raise ArithmeticError("unexpected match")

if __name__ == "__main__":
    check()
