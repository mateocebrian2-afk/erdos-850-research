"""Direct small-start audit of ENDPOINT_LIFT.md, independent of the gap filters."""
from math import gcd


def direct(bound):
    # For each left entry x build all y with x^2|y^5 and y^3|x^10.
    # This uses a smallest-prime-factor sieve and no center parameterization.
    spf = list(range(bound))
    for p in range(2, bound):
        if spf[p] == p:
            for n in range(p*p, bound, p):
                if spf[n] == n:
                    spf[n] = p
    count = middle = 0
    survivors = []
    for x in range(2, bound-1):
        m, ys = x, [1]
        while m > 1:
            p = spf[m]
            r = 0
            while m % p == 0:
                m //= p
                r += 1
            ys = [w * h for power in range((2*r+4)//5, 10*r//3 + 1)
                  for h in [p**power] for w in ys]
        N = x+1
        square = N*N
        for y in ys:
            if y <= x:
                continue
            count += 1
            M = y+1
            if pow(M, 5, square):
                continue
            rem = M
            while rem > 1:
                g = gcd(rem, N)
                if g == 1:
                    break
                rem //= g
            if rem != 1:
                continue
            middle += 1
            print("Passed the center:", (N, M))
            if (x+2)**10 % (y+2)**3 == 0 and (y+2)**5 % (x+2)**2 == 0:
                survivors.append((N, M))
    print("Centers 3 <= N <", bound)
    print("Left candidates:", count, "passing center:", middle)
    print("Survivors:", survivors)
    if survivors:
        raise ArithmeticError("Unexpected survivor")


if __name__ == "__main__":
    direct(2**18)
