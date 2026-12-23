"""Finite exponent synchronization from squarefree external test moduli."""
from one_internal import DATA, factor, seed, BASE

LIMIT = 10000
CASES = [(x, t, [factor(x+i)[0] for i in range(3)]) for x, t, *_ in DATA]


def primes(bound):
    ok = bytearray([1])*(bound+1)
    for p in range(2, bound+1):
        if ok[p]:
            yield p
            for n in range(p*p, bound+1, p):
                ok[n] = 0


SMALL = list(primes(50000))


def prime(q):
    assert q <= 50000**2
    for p in SMALL:
        if p*p > q:
            return True
        if q % p == 0:
            return False
    return True


def add_row(basis, row, r):
    for i, val in enumerate(row):
        if val == 0:
            continue
        if i not in basis:
            u = pow(val, -1, r)
            basis[i] = [v*u % r for v in row]
            return True
        row[:] = [(v-val*w) % r for v, w in zip(row, basis[i])]
    return False


def roots(q, r):
    for j in range(2, q):
        b = pow(j, (q-1)//r, q)
        if b != 1:
            break
    powers = {}
    z = 1
    for k in range(r):
        powers[z] = k
        z = z*b % q
    assert z == 1 and len(powers) == r
    return powers


def unique(q, t, powers):
    # Write a=t*z. Both (a+1)/(t+1) and (a+2)/(t+2) must belong to powers.
    u = t*pow(t+1, -1, q) % q
    v = t*pow(t+2, -1, q) % q
    return not any(z != 1 and (1+u*(z-1)) % q in powers and
                   (1+v*(z-1)) % q in powers for z in powers)


def candidates(v, r, M):
    # q-1 = v*d with d already synchronized, coprime to r.
    d0 = 1 if r == 2 else 2
    for d in range(d0, min(200000, (50000**2-1)//v)+1, 2):
        if d % r and M % d == 0 and prime(v*d+1):
            yield v*d+1


def step(v, r, M):
    assert M % (v//r) == 0 and M % v != 0
    systems = {(x, i): {} for x, t, S in CASES for i in range(3)}
    used = []
    for q in candidates(v, r, M):
        powers = roots(q, r)
        good = {}
        coeff = {}
        changed = False
        for x, t, S in CASES:
            if any(q in s for s in S):
                continue
            if all(len(systems[x, i]) == len(s) for i, s in enumerate(S)):
                continue
            if t not in good:
                good[t] = unique(q, t, powers)
            if not good[t]:
                continue
            for i, s in enumerate(S):
                basis = systems[x, i]
                if len(basis) == len(s):
                    continue
                for p in s:
                    if p not in coeff:
                        # 2 is a square at q = 1 mod 8.
                        den = 4 if p == r == 2 else r
                        coeff[p] = powers[pow(p, (q-1)//den, q)]
                if add_row(basis, [coeff[p] for p in s], r):
                    changed = True
        if changed:
            used.append(q)
        if all(len(systems[x, i]) == len(s)
               for x, t, S in CASES for i, s in enumerate(S)):
            return used
    raise ValueError((v, r, [(x,i) for x,t,S in CASES for i,s in enumerate(S)
                              if len(systems[x,i]) < len(s)]))


def main():
    assert len({x for x, t, S in CASES}) == 16
    for x, t, S in CASES:
        assert all(set(factor(t+i)[0]) <= set(s) for i, s in enumerate(S))
        assert seed(S, t, set().union(*S)) == BASE
    M = BASE
    stages = []
    for r in primes(LIMIT):
        if r == 2:
            continue
        v = r
        while v <= LIMIT:
            if M % v:
                stages.append((v, r))
            v *= r
    stages.sort()
    # For 2**k the base 2 trails the odd bases by one level.
    v = 8
    while v <= 2*LIMIT:
        stages.append((v, 2))
        v *= 2
    rows = 0
    seen = set()
    for v, r in stages:
        qs = step(v, r, M)
        M *= r
        seen.update(qs)
        rows += len(qs)
        print(v, r, *qs, flush=True)
    assert all((M//2) % k == 0 for k in range(1, LIMIT+1))
    print("Stages", len(stages), "rows", rows, "distinct primes", len(seen),
          "largest", max(seen))
    print("Cases", len(CASES), "synchronized through", LIMIT, "lcm bits", (M//2).bit_length())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
