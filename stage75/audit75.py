"""Audit Stage 74 CSV coverage under the assumptions of Stage75.exclude137.

The two order multipliers are irrelevant to the exclusion. No scan over p
or a is performed. The Lean proof applies uniformly at 2^a <= p^3.
"""
import csv
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path

from make75 import polynomials

SOURCE = Path(__file__).resolve().parent.parent / "stage74"
P0 = 970_000_000_000_000


@lru_cache(None)
def certificate(u, k):
    """Recheck the integer coefficients directly, without make75.check."""
    A, B = polynomials(2*k, k, u)
    assert len(A) <= 2*k+1 and len(B) <= k+1
    assert max(sum(map(abs, A)), sum(map(abs, B))) <= P0**2
    for m in range(3*k+1):
        lhs = sum(x*y*comb(u, m-i-j)
                  for i, x in enumerate(A) for j, y in enumerate(A) if i+j <= m)
        rhs = sum(x*B[m-i] for i, x in enumerate(B) if 0 <= m-i < len(B))
        assert lhs == rhs, (u, k, m)
    assert A[0] == B[0] > 0
    odd, v = B[0], 0
    while odd % 2 == 0:
        odd //= 2
        v += 1
    assert odd < P0 and 2*v <= 4*(3*k)
    assert all(16**i*x % 2**(v+1) == 0 for i, x in enumerate(B) if i)


def audit(b, u, d):
    gap = d-b*u
    assert b == 6 and u in range(3, 16, 2) and 2*b < gap <= 40*b
    k = (gap+2*b-1)//(3*b)
    assert 1 <= k <= 13 and (3*k-2)*b < gap <= (3*k+1)*b
    n, e = b*(3*k+1), b+b//2
    assert n <= d and e*(2*k)+3 <= n and 2*(e*k+2)+gap+2 <= 2*n
    certificate(u, k)


def read(name, fields):
    with (SOURCE / name).open(newline="") as stream:
        return [tuple(int(row[f]) for f in fields) for row in csv.DictReader(stream)]


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O to enable all checks.")
    keys = ("b", "u", "d")
    charts = read("survivors74.csv", keys)
    pairs = read("pairs74.csv", keys + ("m_p", "m_q"))
    assert len(charts) == len(set(charts)) == 137
    assert len(pairs) == len(set(pairs)) == 1065
    assert {row[:3] for row in pairs} == set(charts)
    counts = []
    for rows in (charts, pairs):
        for row in rows:
            audit(*row[:3])
        counts.append(Counter(row[1] for row in rows))
    print("Stage 74 CSV coverage under Stage75.exclude137 (b=6, 2^a <= p^3)")
    print(" u   charts   order pairs")
    for u in range(3, 16, 2):
        print(f"{u:2d} {counts[0][u]:8d} {counts[1][u]:13d}")
    print(f"PASS. All {len(charts)} charts and {len(pairs)} order pairs covered "
          f"using {certificate.cache_info().currsize} distinct certificates.")


if __name__ == "__main__":
    main()
