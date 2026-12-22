"""One internal prime at a time. Run from the repository with Python >= 3.9."""
from itertools import product
from math import gcd, prod
from mixed_certificates import DATA, factor, verify

R = (2, 3, 5, 7, 11, 13)
BASE = 2 * prod(R)

# Short replacements for the five old certificates using two internal primes.
# Keep the last internal prime and replace the external list.
SHORT = {
    20002925: (13, 19),
    20047111: (13, 19, 37, 61),
    20049134: (13, 19, 37),
    20084406: (13, 37, 61),
    20095831: (13, 19),
}

# (anchor, missing prime) -> (lift prime, coordinate, external rows)
# A zero missing prime denotes a preliminary lift of all three coordinates.
# Each external row supplies q, an r-th root b and coefficient vectors.
LIFTS = {
    (20002925, 800117): (200029, 2, (
        (2402748349, 1566063275, ((114787, 179122),)),
        (400458059, 288116585, ((135551, 168805),)),
    )),
    (20002925, 167): (83, 0, (
        (453181, 188820, ((7, 67),)),
        (118691, 6775, ((73, 36),)),
    )),
    (20012283, 2223587): (1111793, 1, (
        (33387143791, 19224818919, ((725490, 828826),)),
        (4451619173, 392061987, ((1, 486919),)),
    )),
    (20018408, 6672803): (37, 0, (
        (202021, 83775, ((1, 20),)),
        (158731, 66335, ((15, 6),)),
    )),
    (20018408, 69029): (17257, 0, (
        (345485141, 200892857, ((7512, 6413),)),
        (148065061, 39229736, ((14450, 3878),)),
    )),
    (20045767, 2239): (373, 2, (
        (22402381, 22173213, ((124, 7),)),
        (1018291, 191918, ((85, 131),)),
    )),
    (20045767, 1019): (509, 2, (
        (5095091, 364448, ((354, 313),)),
        (1175791, 1093853, ((1, 38),)),
    )),
    (20045767, 2459): (1229, 2, (
        (5677981, 2873132, ((294, 43),)),
        (5272411, 1172399, ((808, 506),)),
    )),
    (20047111, 1583): (113, 0, (
        (1131131, 976599, ((79, 16, 22),)),
        (522061, 357636, ((26, 59, 0),)),
        (452453, 339636, ((73, 70, 96),)),
    )),
    (20047111, 4259): (2129, 1, (
        (63933871, 18999517, ((82, 1780),)),
        (11624341, 11498238, ((1, 1751),)),
    )),
    (20070968, 6690323): (3345161, 0, (
        (33485061611, 8340230444, ((1, 1104108),)),
        (20091036967, 19004334429, ((1568617, 1212169),)),
    )),
    (20083928, 6694643): (53, 0, (
        (530531, 308286, ((1, 50),)),
        (318319, 74976, ((21, 5),)),
    )),
    (20095831, 410119): (29, 1, (
        (1741741, 516243, ((1, 26),)),
        (870871, 286008, ((26, 14),)),
    )),
    (20097027, 0): (3, -1, (
        (180181, 65892, ((2, 2), (2, 1, 1), (1, 2, 0))),
        (36037, 33279, ((1, 2), (1, 1, 2), (0, 1, 2))),
        (25741, 24210, ((1, 1), (0, 0, 1), (2, 0, 0))),
    )),
    (20097027, 2233003): (372167, 1, (
        (13411410013, 12705734535, ((1, 346407, 176993),)),
        (9579578581, 4944878253, ((268008, 1, 192268),)),
        (6705705007, 4096031205, ((56156, 80514, 195962),)),
    )),
    (20097027, 1423): (79, 0, (
        (14234221, 7499747, ((45, 45),)),
        (4744741, 1672240, ((57, 59),)),
    )),
}


def prime(q):
    return q >= 2 and factor(q)[0] == (q,)


def seed(S, t, P):
    """Overapproximate exponent differences divided by two, separately mod r."""
    possible = {(r, i): (1 << r**len(s)) - 1
                for r in R for i, s in enumerate(S)}
    tests = []
    for q in range(3, 332, 2):
        if q in P or not prime(q):
            continue
        keys = [(r, i) for r in R if (q-1) % (2*r) == 0 for i in range(3)]
        if not keys:
            continue
        starts = [a for a in range(1, q-2)
                  if all(pow((a+i)*(t+i), (q-1)//2, q) == 1 for i in range(3))]
        rows = [[] for _ in starts]
        for r, i in keys:
            bins = {}
            powers = [[pow(p, k*((q-1)//r), q) for k in range(r)] for p in S[i]]
            for index, terms in enumerate(product(*powers)):
                v = prod(terms) % q
                bins[v] = bins.get(v, 0) | (1 << index)
            for row, a in zip(rows, starts):
                v = pow((a+i)*pow(t+i, -1, q), (q-1)//(2*r), q)
                row.append(bins.get(v, 0))
        tests.append((keys, [row for row in rows if all(row)]))

    while True:
        before = possible.copy()
        for keys, rows in tests:
            union = [0]*len(keys)
            for row in rows:
                if all(possible[k] & v for k, v in zip(keys, row)):
                    for j, v in enumerate(row):
                        union[j] |= v
            for k, v in zip(keys, union):
                possible[k] &= v
        if before == possible:
            break
    # Bit 0 is the all-zero exponent difference. It must survive.
    assert set(possible.values()) == {1}, (S, t)
    return BASE


def unique_start(q, r, b, t):
    """Enumerate t times all r roots, omitting t itself."""
    # The sieve of second coordinates can produce extra hits. Check each exactly.
    sieve = bytearray(8*r)
    v = (t+1) % q
    for _ in range(r):
        sieve[v % len(sieve)] = 1
        v = v*b % q
    z = t % q
    A, B = pow(t+1, r, q), pow(t+2, r, q)
    for _ in range(1, r):
        z = z*b % q
        if sieve[((z+1) % q) % len(sieve)]:
            if pow(z+1, r, q) == A and pow(z+2, r, q) == B:
                return False
    return True


def full_rank(rows, r, n):
    a = [list(row) for row in rows]
    for j in range(n):
        k = next((k for k in range(j, len(a)) if a[k][j] % r), None)
        if k is None:
            return False
        a[k], a[j] = a[j], a[k]
        inv = pow(a[j][j], -1, r)
        for k in range(j+1, len(a)):
            u = a[k][j]*inv % r
            a[k] = [(v-u*w) % r for v, w in zip(a[k], a[j])]
    return True


def lift(S, t, P, M, certificate, preliminary=False):
    r, i, rows = certificate
    assert prime(r)
    assert (i == -1 if preliminary else i in range(3))
    coords = list(range(3)) if preliminary else [i]
    systems = {k: [] for k in coords}
    for q, b, vectors in rows:
        assert q not in P and prime(q) and 1 < b < q and pow(b, r, q) == 1
        h, rem = divmod(q-1, r)
        assert not rem and M % h == 0 and (M//h) % r
        assert unique_start(q, r, b, t)
        assert len(vectors) == len(coords)
        for k, row in zip(coords, vectors):
            assert len(row) == len(S[k])
            for p, c in zip(S[k], row):
                assert pow(p, h, q) == pow(b, c, q)
            systems[k].append(row)
    for k in coords:
        assert full_rank(systems[k], r, len(S[k]))
    return M*r


def rejects(i, j, p, t, M):
    k = (p-1)//gcd(p-1, M)
    return i != j and pow(t+i, k, p) != pow(i-j, k, p)


def deficient_powers(x, t, S):
    """Extra internal depths for the optional condition x+i divides Y_i."""
    out = []
    for i, s in enumerate(S):
        for p in s:
            if (t+i) % p:
                continue
            m = p
            while (t+i) % m == 0:
                m *= p
            if (x+i) % m == 0:
                j = 1 if i != 1 else 0
                assert all(pow(a, BASE, m) == 1 for a in S[j])
                out.append((i, m))
    return out


def main():
    assert len({x for x, *_ in DATA}) == len(DATA) == 16
    assert set(SHORT) == {x for x, _, _, internal, _ in DATA if len(internal) > 1}
    print("Short certificates, one per candidate")
    for x, t, ell, internal, external in DATA:
        assert all((t+i) % internal[-1] for i in range(3) if (x+i) % internal[-1] == 0)
        verify(x, t, ell, internal[-1:], SHORT.get(x, external))

    print("All missing primes, each used separately at depth one")
    used = set()
    total = direct = depths = 0
    for x, t, *_ in DATA:
        S = [factor(x+i)[0] for i in range(3)]
        P = set().union(*S)
        M = seed(S, t, P)
        missing = [(j, p) for j in range(3) for p in S[j] if (t+j) % p]
        assert missing and len({p for _, p in missing}) == len(missing)
        easy = [p for j, p in missing if any(rejects(i, j, p, t, M) for i in range(3))]
        direct += len(easy)
        if (x, 0) in LIFTS:
            M = lift(S, t, P, M, LIFTS[x, 0], preliminary=True)
            used.add((x, 0))
        extra = []
        for j, p in missing:
            if p in easy:
                continue
            cert = LIFTS[x, p]
            extended = lift(S, t, P, M, cert)
            assert rejects(cert[1], j, p, t, extended)
            used.add((x, p))
            extra.append(p)
        higher = deficient_powers(x, t, S)
        depths += len(higher)
        print(x, "t", t, "base", easy, "lift", extra, "divisibility (i, power)", higher,
              flush=True)
        total += len(missing)
    assert used == set(LIFTS) and (total, direct) == (62, 47)
    assert depths == 10
    print("Verified", total, "choices across", len(DATA), "cases.", direct,
          "at exponent modulus", BASE, "and", total-direct, "with lifts.")
    print("Additional sharp thresholds for divisibility:", depths)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
