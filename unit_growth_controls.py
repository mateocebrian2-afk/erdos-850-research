"""Small direct cross-checks, real matches and separation examples."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, prod
from cubic_ratio import primes
from growth_screen import growth_pairs
from growth_controls import vp
from shared_residues import witness
from shared_endpoints import states, compatible
from unit_growth import unit_pairs

CAP = 200000


def direct(u, v, r, coupled):
    # Independent reference for the small box. Use a single product residue
    # modulo p^(h+1) times the foreign modulus, without dividing out p^h.
    D = u-v
    P = tuple(primes(abs(D)))
    odd = tuple(a for a in P if a != 2)

    def works(s, p, q, side):
        h = vp(abs(D), p)
        if r % p == 0 and h < 2:
            return False
        own = 1 if r % p == 0 else p**(h+1)
        foreign = 1
        if coupled and q != 2:
            foreign = q if r % q == 0 else q**(vp(abs(D), q)+1)
            assert foreign*(1 if own == 1 else p) <= CAP
        modulus = own*foreign
        values = {1 % modulus}
        for z in side:
            if z == p and own != 1:
                values = {a*z**h % modulus for a in values}
                continue
            orbit = set()
            b = z % modulus
            while b not in orbit:
                orbit.add(b)
                b = b*z % modulus
            values = {a*b % modulus for a in values for b in orbit}
        return any((r*v*A-s*D) % own == 0 and
                   ((A+2*s) % foreign == 0 if r % q == 0
                    else (r*v*(A+2*s)+s*D) % foreign == 0)
                   for A in values)

    out = set()
    for assignment in product((0, 1, -1), repeat=len(odd)):
        sides = [{z for z, k in zip(odd, assignment) if k == s} | (set(P) & {2})
                 for s in (1, -1)]
        for p, q in product(*sides):
            if p != q and works(1, p, q, sides[0]) and works(-1, q, p, sides[1]):
                out.add((p, q))
    return out


def small():
    for r in (1, 3, 5, 9):
        counts = Counter()
        for u, v in product(range(1, 151), repeat=2):
            if u == v or gcd(u, v) != 1:
                continue
            old = set(growth_pairs(u, v, r))
            a = set(unit_pairs(u, v, r))
            b = set(unit_pairs(u, v, r, CAP))
            assert b <= a <= old
            assert a == direct(u, v, r, False), (u, v, r, a)
            assert b == direct(u, v, r, True), (u, v, r, b)
            counts['total'] += 1
            counts['PR10'] += not old
            counts['units'] += not a
            counts['coupled'] += not b
        print("r", r, dict(counts), "survive", counts['total']-counts['coupled'])


def real():
    groups = defaultdict(list)
    for m in range(2, 100002):
        groups[tuple(primes(m-1)), tuple(primes(m+1))].append(m)
    count = tests = pairs = 0
    for (L, R), values in groups.items():
        for m, n in combinations(values, 2):
            count += 1
            A = [p for p in L if vp(n-1, p) > vp(m-1, p)]
            B = [p for p in R if vp(n+1, p) > vp(m+1, p)]
            for r in (1, 3, 5):
                g = gcd(m**r, n)
                u, v = m**r//g, n//g
                true = set(product(A, B))
                for cap in (0, 100, CAP):
                    assert true and true <= set(unit_pairs(u, v, r, cap))
                tests += 1
                pairs += len(true)
    assert (count, tests) == (17, 51)
    print("real matches", count, "ratios", tests, "growth pairs", pairs,
          "retained for caps 0, 100 and", CAP)


def examples():
    for u, v in ((22756, 1), (1159, 4)):
        P = tuple(primes(u-v))
        B = tuple(primes(u*v))
        assert witness(P, B)
        old = list(growth_pairs(u, v))
        a = list(unit_pairs(u, v))
        b = list(unit_pairs(u, v, cap=CAP))
        assert old and not b
        print(u, v, "shared yes", "PR10", old, "units", a, "coupled", b)

    w, a, b, c, d = P = (47, 25657, 72169, 830497, 33836977)
    D = prod(P)
    assert tuple(primes(D)) == P
    assert w % 48 == 47 and a % 16 == b % 16 == 9 and c % 16 == d % 16 == 1
    assert all(p % 24 == 1 and pow(2, (p-1)//3, p) == 1 and
               pow(3, (p-1)//3, p) != 1 and
               all(pow(z, (p-1)//6, p) == 1 for z in P if z != p)
               for p in P[1:])
    assert all(p*p % 9 != 1 for p in (a, b))
    masks = {(s.left, s.right): s for s in states(P, (2, 3))}
    assert compatible(masks[1, 0], masks[9, 16])
    for k in (1, 2):
        for A, g, t in ((w*a*a*c**k, a, -1), (b*b*d**k, b, 1)):
            assert any((A*pow(g, 2*j, 20736)-t) % 20736 == 0 for j in range(432))
    u, v = ((D+1)//2)**2, ((D-1)//2)**2
    assert u-v == D and gcd(u, v) == 1 and u*v % 6 == 0
    old = set(growth_pairs(u, v))
    assert all((p, q) in old for p in P[1:] for q in P[1:] if p != q)
    assert not list(unit_pairs(u, v))
    print("family D", D, "PR10 pairs", len(old), "units 0, lifts mod 20736 OK")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    small()
    real()
    examples()
