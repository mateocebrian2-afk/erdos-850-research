"""Check of the local-weight identity in Proposition 4.1 (DENSITY_THEOREM.md v2).

For starts x <= N and every position i with a witness (m,c) of Lemma 3.1,
and every small prime q in [5, Z] with q not dividing m, the local weight of
l = n_i/m at q must equal the factor contributed by q to
A^{w_i} b_j^{w_j} b_k^{w_k}: A if q | n_i, b_t if q | n_t, 1 otherwise.
The weight b_t * 1[chi_t(q)=1] is used for the class m*l = h_t (mod q).
Evidence only, with a fixed small cutoff Z in place of z."""
import sys
from itertools import combinations
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
Z = 200
def primes(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out
def leg(a, q):
    a %= q
    return 0 if a == 0 else (1 if pow(a, (q - 1) // 2, q) == 1 else -1)
Q = [q for q in range(5, Z + 1) if all(q % p for p in range(2, int(q ** .5) + 1))]
checked = bad = 0
for x in range(1, N + 1):
    ns = [x, x + 1, x + 2]
    P = [primes(v) for v in ns]
    for i in range(3):
        j, k = [t for t in range(3) if t != i]
        n = ns[i]; h = {j: i - j, k: i - k}
        rows = [q for t in (j, k) for q in P[t] if q != 2]
        for r in range(1, len(P[i]) + 1):
            for S in combinations(P[i], r):
                d = 1
                for p in S: d *= p
                if any(leg(d, q) != 1 for q in rows): continue
                e = n // d
                m, case = (d, 1) if d <= e else (e, 2)
                A = {t: (m if case == 1 else h[t] * m) for t in (j, k)}
                l = n // m
                for q in Q:
                    if m % q == 0: continue
                    true = 'i' if n % q == 0 else ('j' if ns[j] % q == 0 else ('k' if ns[k] % q == 0 else '-'))
                    cls = '-'
                    if l % q == 0: cls = 'i'
                    for t, name in ((j, 'j'), (k, 'k')):
                        if (m * l - h[t]) % q == 0:
                            cls = name
                            if leg(A[t], q) != 1: cls = 'ZERO'
                    checked += 1
                    if cls != true: bad += 1
print(f"N={N} Z={Z} local checks={checked} mismatches={bad}")
