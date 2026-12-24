"""Finite consistency checks for CENTER_RANK_TWO.md (Python 3.9+, no packages)."""
from itertools import product
from math import factorial, gcd, prod
from fractions import Fraction


def require(test, *data):
    if not test:
        raise ArithmeticError(data)


def classify():
    # Normalized rows (valuation of m, change from m to n, change from m to K).
    rows = set()
    for x, y in product(range(1, 8), repeat=2):
        for z in ([min(x, y)] if x != y else range(x, x+7)):
            g = gcd(x, y, z)
            rows.add((x//g, (y-x)//g, (z-x)//g))
    rises = [r for r in rows if r[1] > 0]
    others = [r for r in rows if r[1] < 0 or r[2] > 0]
    total = 0
    for (a, T, _), (d, l, k), (x, y, z) in product(rises, others, rows):
        det = a*(l*z-k*y) - T*(d*z-k*x)
        require((det == 0) == ((x, y, z) in [(a,T,0), (d,l,k)]))
        total += 1
    print("normalized row determinants checked:", total)


def lift():
    counts = [0, 0]
    for gain, p, depth, eps in product((0, 1), (3,5,7,11,13,17,19), range(1,4), (-1,1)):
        mod = p**(depth+1)
        for digit in range(1, p):
            u = digit*p**depth
            m = eps*(1+u) % mod
            K = -2 * pow(m+eps, -1, mod) % mod
            n = (m + K*(m*m-1)*pow(2,-1,mod)) % mod
            require(n == eps % mod)
            Z = n * pow(m if gain else K, -1, mod) % mod
            Q = (K * pow(m,-1,mod) if gain else m * pow(K,-1,mod)) % mod
            for T, R in product(range(3,10), range(1,6)):
                h = gcd(T,R)
                for a in range(1, (T-1)//2+1):
                    for d in range(1 if gain else R+1, 9):
                        if gcd(a,T)*gcd(d,R) != 1:
                            continue
                        W = ((2*T+2*a)*R+3*d*T if gain else (a-2*T)*R+3*d*T)//h
                        diff = pow(m,T*R//h,mod) - pow(Z,a*R//h,mod)*pow(Q,d*T//h,mod)
                        require((diff % mod == 0) == (diff % p == 0 and W % p == 0))
                        counts[gain] += 1
    print("first-order congruences checked (loss, gain):", *counts)


def runge():
    count = 0
    for T in range(3, 24):
        for c in range(2,T,2):
            s = T-c
            table = []
            for j in range(T+1):
                row = [1]
                for k in range(1,25):
                    num = j*s**k * prod(j-c*k-s*b for b in range(1,k))
                    q, r = divmod(num, factorial(k))
                    require(not r and abs(q) <= (10*T*s*s)**k)
                    row.append(q)
                    count += 1
                table.append(row)
            for k in range(25):
                require(table[T][k]-table[c][k] == (s*s if k==1 else 0))
                for j in range(2,T+1):
                    require(table[j][k] == sum(table[1][r]*table[j-1][k-r] for r in range(k+1)))
    print("scaled series coefficients checked:", count)


def bounds():
    # Enclose exp(x) by a partial sum and a geometric tail.
    def exp_interval(x):
        terms = [Fraction(x)**k / factorial(k) for k in range(151)]
        lo = sum(terms)
        return lo, lo + terms[-1] * x / (151-x)
    require(exp_interval(30)[1] < 2*10**13)
    require(exp_interval(7)[0] > 900)
    require(exp_interval(1)[1] < 3)
    require(exp_interval(40)[0] > 2*10**16)
    require(exp_interval(21)[0] > 10**9)
    require(exp_interval(3)[0] > 14)
    require(2*10**16//50 > 3*10**14 + 100 + 12*40)
    print("rational controls for the final cutoff passed")


def cross_ratios():
    def support(n):
        p = 2
        while p*p <= n:
            if n % p == 0:
                yield p
                while n % p == 0:
                    n //= p
            p += 1
        if n > 1:
            yield n

    def changes(r):
        return set(support(r.numerator * r.denominator))

    count = 0
    for y in range(2, 151):
        for x in range(1, y):
            ratios = [Fraction(y+i, x+i) for i in range(3)]
            for i, j in ((0,1), (0,2), (1,2)):
                r = ratios[j]/ratios[i]
                require(changes(r) <= changes(ratios[i]) | changes(ratios[j]))
                require(1-r == Fraction((j-i)*(y-x), (y+i)*(x+j)))
                require(r*(x+j)/(x+i)-1 == Fraction(j-i, y+i))
                count += 1
    print("two cross-ratio identities and support inclusion checked:", count)


if __name__ == "__main__":
    classify()
    lift()
    runge()
    bounds()
    cross_ratios()
