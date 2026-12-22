"""Erdos 850, F <= 3000. Supply seven stdout files in residue order, or none for replay."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path
import sys
from slope import primes, pp, test


def both(n):
    # Every prime is unused, on the left or on the right. Require both sides.
    return 3**n - 2*2**n + 1


@lru_cache(None)
def endpoint_count(n, twos):
    # n odd endpoint primes. Distribute the 2-part of the denominator as well.
    if not twos:
        return both(n)
    no_growth = 3 + (1 if twos == 1 else 2)  # t=1, then t=2
    return no_growth*both(n) + (both(n+1)-both(n))


def census():
    fractions = assigned = total = 0
    for b in range(1, 2999):
        twos = (b & -b).bit_length()-1
        factor = 3**(len(primes(b)) - bool(twos))
        for a in range(1, (3000-b)//2+1):
            if gcd(a, b) > 1:
                continue
            fractions += 1
            g = abs(b-a)
            if g <= 1:
                continue
            f = b+2*a
            n = len(primes(f)) - bool(twos)
            mid = 2**len(primes(g))-1
            count = endpoint_count(n, twos)*mid
            if f % 3 == g % 3 == 0:
                shared = endpoint_count(n, twos)-endpoint_count(n-1, twos)
                count -= shared*((mid+1)//2)
            assigned += count > 0
            total += factor*count
    return fractions, assigned, total


@lru_cache(12000)
def subgroup(q, support, m):
    # Used only at small moduli.
    group = {1}
    for p in support:
        step = pow(p, m, q)
        for a in list(group):
            t = a*step % q
            while t not in group:
                group.add(t)
                t = t*step % q
    return group


def options(a, b, d, s, i, m):
    checks = [(q, d[i]) for p, q in pp(a)]
    for j in range(3):
        if j != i:
            checks.extend((p, d[i]) for p in s[j]+primes(d[j]) if p != 2)
    for p, w in pp(d[i]):
        if p != 2:
            q = w*p
            checks.append((q, (b+(-1 if i == 1 else 2)*a)*pow(b//d[i], -1, q)))
    values = [prod(p**e for p, e in zip(s[i], es))
              for es in product(range(m), repeat=len(s[i]))]
    for q, r in sorted(checks):
        if gcd(r, q) > 1:
            return []
        inv = pow(r, -1, q)
        if q % 2:
            p, = primes(q)
            order = q//p*(p-1)
            for h in primes(order):
                while order % h == 0 and all(pow(z, m*(order//h), q) == 1 for z in s[i]):
                    order //= h
            values = [v for v in values if pow(v*inv, order, q) == 1]
        else:
            group = subgroup(q, s[i], m)
            values = [v for v in values if v*inv % q in group]
        if not values:
            break
    return values


def joint(a, b, d, s, m):
    blocks = [options(a, b, d, s, i, m) for i in range(3)]
    if not all(blocks):
        return 'single'
    # A union of Cartesian products, with one bit per exponent vector in a block.
    states = {tuple((1 << len(vs))-1 for vs in blocks)}
    for q in range(3, 400, 2):
        if a*b % q == 0 or primes(q) != (q,):
            continue
        tables = []
        for i, vs in enumerate(blocks):
            tab = [0]*q
            if q in s[i]:
                tab[0] = (1 << len(vs))-1
            else:
                h = subgroup(q, s[i], m)
                for j, v in enumerate(vs):
                    for z in h:
                        tab[b*v*z % q] |= 1 << j
            tables.append(tab)
        possible = set()
        for x in range(q):
            if any(q in s[i] and (x+i) % q for i in range(3)):
                continue
            bits = tuple(tables[i][d[i]*(b+a*(x+(i+1)%3)*(x+(i+2)%3)) % q]
                         for i in range(3))
            if all(bits):
                possible.add(bits)
        states = {(u&r, v&t, w&z) for u, v, w in states
                  for r, t, z in possible if u&r and v&t and w&z}
        if not states:
            return q
    return None


def finish(a, b, d, s):
    if any(2 in s[i] for i in (0, 2)) and b % 4 == 0:
        if b % 8:
            return 'valuation'
        if (a - b//(b & -b)) % 4:
            return 'odd_part'
    for m in (6, 4, 10):
        result = joint(a, b, d, s, m)
        if result:
            return f'm={m} {result}'
    raise AssertionError((a, b, d, s))


def read(args):
    if not args:
        lines = Path('slope3000.log').read_text().splitlines()
        return [tuple(map(int, line.split()[:8])) for line in lines if line[0].isdigit()]
    assert len(args) == 7
    rows, counts = [], []
    for j, name in enumerate(args, 1):
        lines = Path(name).read_text().splitlines()
        assert lines[-2] == 'fractions assigned rows single_pass pell_pass survivors'
        counts.append(tuple(map(int, lines[-1].split())))
        assert len(lines)-2 == counts[-1][-1]
        for line in lines[:-2]:
            assert line.startswith('survivors ')
            row = tuple(map(int, line.split()[1:]))
            assert (row[1]-j) % 7 == 0
            rows.append(row)
    assert tuple(map(sum, zip(*counts))) == TOTALS
    return rows


TOTALS = (1368093, 1056124, 138233970, 3032292, 118764, 860)
if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    rows = read(sys.argv[1:])
    assert len(rows) == len(set(rows)) == TOTALS[-1]
    assert census() == TOTALS[:3]
    print('fractions assigned rows single_pass pell_pass survivors', *TOTALS)
    print('a b d0 d1 d2 rad_u0 rad_u1 rad_u2 exclusion')
    counts = Counter()
    controls = Counter()
    for row in sorted(rows):
        a, b, *z = row
        d, s = tuple(z[:3]), tuple(map(primes, z[3:]))
        assert 2*a+b <= 3000 and gcd(a, b) == 1
        assert test(a, b, d, s) == 'left'
        reason = finish(a, b, d, s)
        if reason in ('valuation', 'odd_part'):
            for m in (6, 4, 10):
                if joint(a, b, d, s, m):
                    controls[m] += 1
                    break
            else:
                raise AssertionError(row)
        print(*row, reason)
        counts[reason.split()[0]] += 1
    print('Eliminated', sorted(counts.items()))
    print('Repeat of reciprocity rows by exponents alone', sorted(controls.items()))
    print('No survivors.')
