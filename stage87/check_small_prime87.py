"""Reproduce the prime gap certificates in SmallPrime87.lean.

Run with Python 3.9 or later. This check is optional. The Lean kernel verifies
all interval endpoints, primality, counts and inequalities independently.
"""

from math import factorial, gcd, isqrt
from pathlib import Path
import re


def rows():
    lo = 300
    while lo < 100_000:
        hi = min(99_999, (237 * lo) // 200)
        upper = (3 * lo - 1) // 2
        b = isqrt(upper)
        F = factorial(b)
        l = hi.bit_length() - 1
        # k primes above 2^l contribute at least 0.69 l k in log-height.
        k = (100 * hi + 345 * l - 1) // (345 * l)
        primes = [p for p in range(hi + 1, upper + 1) if gcd(p, F) == 1][:k]
        assert len(primes) == k
        gaps = bytes(x - y for x, y in zip(primes, [hi] + primes))
        yield f"{lo} {hi} {b} {l} {k} 0x{gaps[::-1].hex()}"
        lo = hi + 1


if __name__ == "__main__":
    text = Path(__file__).with_name("SmallPrime87.lean").read_text()
    actual = re.findall(r"· exact row ([^\n]+)", text)
    expected = list(rows())
    if actual != expected:
        raise SystemExit("Certificate mismatch")
    print(f"Checked {len(expected)} certificates.")
