"""Finite controls for DENSITY_RANK.md. Python 3.8+, no dependencies."""
from fractions import Fraction
from math import isqrt


def check_constants():
    # sqrt(2.002) < 1.415 and log(1000) < 7 since e > 2.7.
    a = Fraction(19, 40)
    v = Fraction(1, 1000)
    upper = Fraction(1415, 1000)
    assert upper**2 > 2*(1+v) and Fraction(27, 10)**7 > 1000
    for eta, delta in [(0, Fraction(1, 25)), (v, Fraction(1, 30))]:
        savings = ((1-v)*(1-a)-a-7*eta,
                   (1-v)*(1-a)/2-7*eta,
                   a*(Fraction(3, 2)-upper)-7*eta/2)
        assert min(savings) > delta
        print("eta", eta, "savings at least", *savings, "target", delta)


def primes_by_number(N):
    table = [[] for _ in range(N+1)]
    for p in range(2, N+1):
        if not table[p]:
            for n in range(p, N+1, p):
                table[n].append(p)
    return table


def negative(n, q):
    assert q % 2 and n % q
    return pow(n, (q-1)//2, q) == q-1


def distance(x, i, S, audit):
    n = x+i
    rows = [(q, i-j) for j in range(3) if j != i for q in S[j] if q > 2]
    columns = [sum(1 << r for r, (q, _) in enumerate(rows) if negative(p, q))
               for p in S[i]]
    words = [0]
    for col in columns:
        words += [v ^ col for v in words]
    if audit:
        direct = []
        # Independent square tables and direct divisibility, no bit matrices.
        for d in range(2, n+1):
            if n % d or any(d % (a*a) == 0 for a in range(2, isqrt(d)+1)):
                continue
            hits = 0
            for q, h in rows:
                squares = {j*j % q for j in range(1, q)}
                v = d % q not in squares
                m, b = (d, 1) if d*d <= n else (n//d, h)
                assert m*m <= n and (v == (b*m % q not in squares))
                hits += v
            direct.append(hits)
        assert sorted(direct) == sorted(bin(w).count('1') for w in words[1:])
    # Infinity for an empty column set.
    return min((bin(w).count('1') for w in words[1:]), default=10**9)


def main():
    check_constants()
    end = 100000
    table = primes_by_number(end+2)
    full = two = tolerant = 0
    for x in range(1, end+1):
        S = table[x:x+3]
        d = sorted(distance(x, i, S, x <= 1000) for i in range(3))
        full += d[0] > 0
        two += d[1] > 0
        tolerant += d[0] > 1
    print("Direct square-table cross-check through 1000 passed")
    print("Starts", end, "all three full", full, "at least two full", two,
          "all three tolerate one deletion", tolerant)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
