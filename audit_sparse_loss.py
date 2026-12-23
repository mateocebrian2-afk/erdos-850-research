"""Finite exact checks for SPARSE_LOSS.md. Run with Python 3, assertions on."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O")


def coefficient(j, k, n, c):
    if k == 0:
        return Q(1)
    value = Q(j, n*k)
    for i in range(1, k):
        value *= Q(j-c*k-i*n, n*i)
    return value


def multiply(x, y):
    return [sum(x[i]*y[k-i] for i in range(k+1)) for k in range(len(x))]


def series():
    # If H=U/xi, then H^(n+c)-H^c=u. Build powers by convolution.
    count = 0
    for n in range(2, 15):
        for c in range(1, n//2+1):
            one = [Q(1)] + [Q(0)]*10
            base = [coefficient(1, k, n, c) for k in range(11)]
            powers = [one]
            for j in range(1, n+c+1):
                powers.append(multiply(powers[-1], base))
            assert [b-a for a, b in zip(powers[c], powers[n+c])] == [0, 1]+[0]*9
            for j, row in enumerate(powers[:-1]):
                for k, x in enumerate(row):
                    assert coefficient(j, k, n, c) == x
                    assert (n**(2*k)*x).denominator == 1
                    assert abs(x) <= 2**(3*k+1)
                    count += 1
    print("Expansion coefficients checked through order 10:", count)


def counts():
    wraps = budgets = 0
    for d in range(3, 101):
        for a in range(1, (d+1)//2):
            if gcd(d, a) != 1:
                continue
            extra = 0
            for length in range(1, d+1):
                extra += ((length-1)*a % d < a)
                assert extra == 1 + (length-1)*a//d
                assert extra*d >= length*a-d
                wraps += 1
            assert extra == a
    for h in range(100, 10001):
        S = Q(h, 100)
        P = -(-64*S//1)
        R = -(-100000*S*S//1)
        k0 = 2*(P+3)
        assert (1+Q(k0, R))**2*(P+4) < P*(1+1/S-Q(1, R))
        budgets += 1
    print("Residue progression lengths:", wraps)
    print("Dimension inequalities on S=1.00,1.01,...,100.00:", budgets)


def positions():
    count = 0
    for d, a, v, r in [(3,1,3,1), (7,3,11,2), (13,2,5,2), (17,5,17,5)]:
        seen = {}
        for i, w, p, k in product(range(min(d, 9)), range(min(v, 9)), range(3), range(9)):
            j0 = i*a % d
            ell = w*r % v + p*v
            for j in ([j0, j0+d] if j0 < a else [j0]):
                h, rho = divmod(j-a*k, d)
                for s in range(k+1):
                    b = ell-v*k+v*h+r*s
                    I, J = i-k, w+s
                    pp, rem = divmod(rho-I*a, d)
                    qq, rem2 = divmod(b-J*r, v)
                    assert rem == rem2 == 0
                    key = I, J, pp+qq
                    assert seen.setdefault(key, (rho, b)) == (rho, b)
                    weight = rho*v + b*d
                    assert weight == I*a*v + J*r*d + (pp+qq)*d*v
                    assert weight == j*v + ell*d - k*(d+a)*v + s*r*d
                    assert 2*weight <= 2*(j*v+ell*d)-k*d*v
                    count += 1
    print("Position and weight checks:", count)


def powers():
    # Raise both identities to d to avoid extracting radicals.
    count = ties = 0
    X, Y = Q(5), Q(7)
    for d, a, v, r in [(3,1,3,1), (5,2,7,3), (9,4,5,1), (6,1,9,4)]:
        ratio = 2*X**d/Y**v
        for I, J, K in product(range(-4, 5), repeat=3):
            Delta = I*a*v+J*r*d+K*d*v
            zd = Q(2)**(-I*a)*Y**Delta
            assert zd**v == Q(2)**((J*r+K*v)*d)*X**(Delta*d)*ratio**(-Delta)
            count += 1
            ties += Delta == 0 and (I, J, K) != (0, 0, 0)
    print("Power comparisons (including nontrivial ties):", count, "ties:", ties)


def boxes():
    count = weights = 0
    for A, B in [(3, 5), (7, 2), (13, 21), (48, 25), (30, 30)]:
        for i, j in product(range(1, 10, 2), repeat=2):
            for prime in (5, 13, 17, 29, 37, 41):
                if i*j % prime == 0 or prime > max(A, B):
                    continue
                totals = {}
                for a, b in product(range(1, A+1), range(1, B+1)):
                    W = 2*i*j + a*j + 3*b*i
                    if W % prime == 0:
                        key = b if A >= B else a
                        totals[key] = totals.get(key, 0) + 1
                assert all(n*prime <= 2*max(A, B) for n in totals.values())
                assert sum(totals.values())*prime <= 2*A*B
                count += 1
    for k in range(101):
        for s in range(k+1):
            # Weight identity after reciprocating and raising to power 200.
            assert max(2**s, 2**(k-s))**2 == 2**k * 2**abs(2*s-k)
            weights += 1
    print("Eligible-prime rectangle tests:", count)
    print("Dyadic weight identities:", weights)


if __name__ == "__main__":
    series()
    counts()
    positions()
    powers()
    boxes()
    print("All assertions passed. Finite checks only.")
