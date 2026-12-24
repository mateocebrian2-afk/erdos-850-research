"""Small W certificate for CUBIC_QUOTIENTS.md. Standard Python 3, integers only."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

LIMIT = 680
TARGET = Fraction(131, 66)


def by_w():
    """Choose W,h,i,j,a. The equation for W determines b."""
    for W in range(2, LIMIT, 2):
        ps = [p for p in range(5, W + 1, 4)
              if W % p == 0 and all(p % d for d in range(2, isqrt(p) + 1))]
        if len(ps) < 2:
            continue
        for h in range(2, W, 2):
            for i in range(1, W // h + 1, 2):
                T = h * i
                for j in range(1, W // T + 1, 2):
                    if gcd(i, j) != 1:
                        continue
                    R = h * j
                    for a in range(1, (T - 1) // 6 + 1, 2):
                        if gcd(a, T) != 1:
                            continue
                        b, rem = divmod(W - (T + a) * j, 3 * i)
                        if not rem and b > 0 and gcd(b, R) == 1:
                            yield W, T, R, a, b


def by_powers():
    """Cross-check by looping over T,R,a,b and sieving W by prime pairs."""
    primes = []
    for p in range(2, LIMIT):
        if all(p % d for d in primes):
            primes.append(p)
    good = set()
    for p in primes:
        for q in primes:
            if p < q and p % 4 == q % 4 == 1:
                good.update(range(2 * p * q, LIMIT, 2 * p * q))
    for T in range(8, LIMIT, 2):
        for R in range(2, LIMIT, 2):
            h = gcd(T, R)
            if T * R >= LIMIT * h or (T // h) % 2 == 0 or (R // h) % 2 == 0:
                continue
            for a in range(1, T):
                if (T + a) * R + 3 * T >= LIMIT * h or 6 * a >= T:
                    break
                if gcd(a, T) != 1:
                    continue
                for b in range(1, LIMIT):
                    W = ((T + a) * R + 3 * b * T) // h
                    if W >= LIMIT:
                        break
                    if W in good and gcd(b, R) == 1:
                        yield W, T, R, a, b


def relations(h, a, b):
    yield h, 0
    yield 0, h
    for k in range(1, h // 2):
        u, w = 2 * a * k % h, 2 * b * k % h
        for r in (u, u - h):
            for s in (w, w - h):
                yield r, s


def certify(row):
    W, T, R, a, b = row
    t, v, h = T // 2, R + b, gcd(T, R)
    # The integer norm is in units of 1/(tv).
    size, u, w = min((max(abs(u*v), abs(w*t), abs(u*v + w*t)), u, w)
                     for u, w in relations(h, a, b))
    # Independently check membership. As a is a unit modulo h, the even
    # pair represents (2ak,2bk) iff b*u == a*w mod h.
    if (u, w) == (0, 0) or u % 2 or w % 2 or (b*u - a*w) % h:
        raise ArithmeticError((row, u, w))
    score = Fraction(6*v + 2*(R+3)*t + 6*size + min(3*v, 6*t), 2*t*v)
    # Recompute using positive and negative parts and rational arithmetic.
    delta = max(Fraction(max(0, e*u), t) + Fraction(max(0, e*w), v)
                for e in (-1, 1))
    alt = (Fraction(3, t) + Fraction(R+3, v) + 3*delta
           + min(Fraction(3, 2*t), Fraction(3, v)))
    if score != alt or score > TARGET:
        raise ArithmeticError((row, score, alt))
    return score, row, (u, w)


def main():
    rows = sorted(by_w())
    if not rows or rows != sorted(by_powers()):
        raise ArithmeticError("tuple enumeration disagreement")
    counts = Counter(r[0] for r in rows)
    print("W < 680, both enumerations agree on", len(rows), "tuples")
    print("counts by W:", sorted(counts.items()))
    certs = [certify(r) for r in rows]
    print("certificates using two nonzero coordinates:",
          sum(u*w != 0 for _, _, (u, w) in certs))
    score, row, pair = max(certs)
    print("largest upper bound:", score, "at (W,T,R,a,b) =", row, "relation", pair)
    print("smallest certified margin:", 2 - score)
    print("No use of the external cubic inequality in this computation.")


if __name__ == "__main__":
    main()
