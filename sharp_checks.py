"""Finite consistency checks for SHARP_RANK.md. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod

from density_checks import distance, primes_by_number


def margins():
    # The boundary strip, the two-small case, and the two CRT ranges.
    a, b = F(47, 50), F(4, 5)
    savings = (F(1, 2)+1-a, F(1, 2)+(1-b)/2,
               F(7, 4)-2*a+b, F(7, 4)*a-2+a)
    for s in savings:
        assert 0 < 3-s and (3-s)**2 < 6
    print("Ordinary pair savings", *savings)
    # Normalize both weighted exponents after adding 3 by B = sqrt(3/2).
    B2 = F(3, 2)
    assert 2*F(1, 2)+(F(1, 2)+F(1, 4))*2/B2 == 2
    assert 1+F(3, 2)/B2 == 2
    for e, f, g in product((-1, 1), repeat=3):
        # Signs at i, j and the two overlapping tests at k, with
        # the fourth sign checked in the inner loop.
        for h in (-1, 1):
            allowed = (e == 1)+(f == 1)+(g == h == 1)
            assert 4*(allowed-3) == -7+2*e+2*f+g+h+g*h
    print("Local simultaneous sieve identity passed")


def local_counts():
    table = primes_by_number(101)
    for q in range(5, 102):
        if table[q] != [q]:
            continue
        signs = 1 if q % 4 == 1 else -1
        counts = [0]*3
        for a, b in product(range(q), repeat=2):
            n = (a*a+b*b) % q
            if (a or b) and n < 3:
                counts[2-n] += 1
        assert counts == [q-signs, q-signs, (1+signs)*(q-1)]
    print("Primitive residue counts checked for primes from 5 to 101")


def lower_examples(limit):
    # All n with the required local properties, independent of how
    # a sum of squares is chosen. Test the actual matrices as well.
    table = primes_by_number(limit+2)
    examples = []
    for n in range(9, limit+3, 16):
        if n % 15 != 11 or any(p % 4 != 1 for p in table[n]):
            continue
        x = n-2
        S = table[x:x+3]
        if len(S[0]) <= len(S[1])+len(S[2]):
            continue
        assert isqrt(n-1)**2 != n-1 and x % 5 == 4
        assert distance(x, 0, S, False) == distance(x, 1, S, False) == 0
        examples.append(x)
    print("Lower construction through", limit, "count", len(examples),
          "first five", examples[:5])
    assert len(examples) == 8 and examples[0] == 399399


def multiplicities():
    roots = set()
    for a in range(1, 301):
        for b in range(1, 301):
            n = a*a+b*b
            if n % 2 and gcd(a, b) == 1:
                t = a*pow(b, -1, n) % n
                assert (t*t+1) % n == 0 and (n, t) not in roots
                roots.add((n, t))
    print("Positive primitive pairs in [1,300]^2 with odd norm", len(roots))


def family():
    # A complete period for x modulo 105 since 17 is invertible there.
    for r in range(3, 105, 7):
        u = 73+510*r
        x, rem = divmod(u*u-25, 17)
        assert not rem and (x % 3, x % 5, x % 7) == (0, 2, 1)
    for q in (3, 5, 7):
        squares = {i*i % q for i in range(q)}
        starts = [y for y in range(q)
                  if all(((x+i) % q == 0) == ((y+i) % q == 0)
                         for i in range(3))]
        twice = [y for y in starts if (y+2)*pow(2, -1, q) % q in squares]
        if q == 3:
            assert all((y+2) % q not in squares for y in starts)
        else:
            i = 0 if q == 5 else 1
            if q == 5:
                assert all((y+1) % q not in squares for y in starts)
            assert twice == [i+1]
            assert all((y+i)*pow(x+i, -1, q) % q not in squares for y in twice)
        print("Modulus", q, "matching starts", starts, "twice-square last", twice)


def lifted(S, i, extra=None, fixed=None):
    # Rows (modulus, coefficients) for the 2-part of each foreign group.
    rows = []
    for j in range(3):
        if i == j:
            continue
        for q in S[j]:
            if q == 2:
                continue
            order = (q-1) & -(q-1)
            odd = (q-1)//order
            g = 2
            while pow(g, (q-1)//2, q) == 1:
                g += 1
            base = pow(g, odd, q)
            row = []
            for p in S[i]:
                z = pow(p, odd, q)
                value, power = 0, base
                bit = 1
                while bit < order:
                    if pow(z, order//(2*bit), q) != 1:
                        value += bit
                        z = z*pow(power, -1, q) % q
                    power = power*power % q
                    bit *= 2
                assert z == 1 and pow(base, value, q) == pow(p, odd, q)
                row.append(value)
            rows.append((order, row+[0]))
    if fixed:
        rows.append(fixed)
    if extra:
        rows.append(extra)

    return project(S[i], rows)


def project(support, rows):
    equations = []
    while rows:
        reduced = []
        for mod, row in rows:
            common = gcd(mod, *row)
            if common < mod:
                reduced.append((mod//common, [a//common for a in row]))
        if not reduced:
            break
        reduced.sort()
        mod, row = reduced.pop()
        if not any(a % 2 for a in row[:-1]):
            return []
        pivot = next(j for j, a in enumerate(row) if a % 2)
        inv = pow(row[pivot], -1, mod)
        row = [a*inv % mod for a in row]
        equations.append(row)
        rows = [(m, [(a-v[pivot]*b) % m for a, b in zip(v, row)])
                for m, v in reduced]
    out = []
    for bits in product(range(2), repeat=len(support)):
        if all(sum(a*b for a, b in zip(bits, row)) % 2 == row[-1] % 2 for row in equations):
            out.append(prod(p for p, bit in zip(support, bits) if bit))
    return out


def check_projection():
    # Exhaust all two-variable systems with a mod 4 and a mod 2 row.
    for r in product(range(4), repeat=3):
        for s in product(range(2), repeat=3):
            rows = [(4, r), (2, s)]
            direct = {2**(x % 2)*3**(y % 2) for x, y in product(range(4), repeat=2)
                      if all((a*x+b*y-c) % m == 0 for m, (a, b, c) in rows)}
            assert set(project([2, 3], rows)) == direct
    print("Affine parity projection checked on 512 systems")


def refine(x, S, triples, fixed):
    for q in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 73, 89, 97, 101, 109, 113,
              137, 157, 181, 193, 229, 233, 241, 257):
        if not triples or triples == [(1, 1, 1)]:
            break
        if any((x+i) % q == 0 for i in range(3)):
            continue
        assert all(q % p for p in range(2, isqrt(q)+1))
        order = (q-1) & -(q-1)
        odd = (q-1)//order
        base = next(pow(g, odd, q) for g in range(2, q) if pow(g, (q-1)//2, q) != 1)
        logs = {pow(base, j, q): j for j in range(order)}
        def index(p):
            return logs[pow(p, odd, q)]
        choices = []
        for i in range(3):
            row = [index(p) for p in S[i]]
            cache = {}
            table = {}
            for y in range(1, q-2):
                rhs = (index(y+i)-index(x+i)) % order
                if rhs not in cache:
                    cache[rhs] = set(lifted(S, i, (order, row+[rhs]), fixed[i]))
                table[y] = cache[rhs]
            choices.append(table)
        triples = [ds for ds in triples if any(
            all(d in choices[i][y] for i, d in enumerate(ds)) for y in range(1, q-2))]
    return triples


def progression():
    # r = 3 + 7t. Trial division suffices even at the last term.
    def start(t):
        return ((73+510*(3+7*t))**2-25)//17

    stop = 1000
    bound = isqrt(start(stop-1)+2)
    sieve = bytearray([1])*(bound+1)
    primes = []
    for p in range(2, bound+1):
        if sieve[p]:
            primes.append(p)
            for multiple in range(p*p, bound+1, p):
                sieve[multiple] = 0

    def support(n):
        S = []
        for p in primes:
            if p*p > n:
                break
            if n % p == 0:
                S.append(p)
                while n % p == 0:
                    n //= p
        if n > 1:
            S.append(n)
        return S

    def ordinary(x, i, S):
        ds = [1]
        for p in S[i]:
            ds += [p*d for d in ds]
        foreign = [q for j in range(3) if j != i for q in S[j] if q > 2]
        for d in ds[1:]:
            m = (x+i)//d
            if m < d and any(isqrt(h*m)**2 == h*m for h in range(1, i+1)):
                continue
            if all(pow(d, (q-1)//2, q) == 1 for q in foreign):
                return True
        return False

    pending = []
    counts = [0]*4
    for t in range(stop):
        x = start(t)
        S = [support(x+i) for i in range(3)]
        assert all(distance(x, i, S, False) == 0 for i in (1, 2))
        number = sum(ordinary(x, i, S) for i in range(3))
        counts[number] += 1
        # Cross-check every start, including those certified by Section 5.
        log5 = {pow(2, j, 5): j for j in range(4)}
        for y in (1, 2):
            fixed = [(4, [log5[p % 5] for p in S[i]]+
                      [(log5[(y+i) % 5]-log5[(x+i) % 5]) % 4])
                     for i in range(3)]
            options = [lifted(S, i, fixed=fixed[i]) for i in range(3)]
            triples = [ds for ds in product(*options) if len(set(ds)) == 3]
            if y == x % 5:
                assert all(1 in opts for opts in options)
                triples.append((1, 1, 1))
            result = refine(x, S, triples, fixed)
            if y == x % 5:
                assert (1, 1, 1) in result
                result.remove((1, 1, 1))
            if result:
                pending.append((t, y))
    print("Progression 0 <= t <=", stop-1, "last x", start(stop-1))
    print("Positions with ordinary witnesses (0,1,2,3)", *counts)
    print("Certified by Section 5", counts[0]+counts[1])
    print("Survivors after lifts and external tests", pending)
    assert not pending and counts == [34, 776, 187, 3]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    margins()
    local_counts()
    multiplicities()
    family()
    check_projection()
    lower_examples(1000000)
    progression()
