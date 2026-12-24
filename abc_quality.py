"""Quality of the abc triples (n(n+2), 1, (n+1)^2) for 1 <= n <= LIMIT (ABC_CONDITIONAL_ANALYSIS.md).

quality(n) = 2 log(n+1) / log R(n), with R(n) = rad(n(n+1)(n+2)).
By Proposition 2 of the note, a solution (x, y) of #850 needs quality(y) > 2.
Evidence only; the proved range is PARTNER_HEIGHT_SCAN.md (R(n) >= 20n for 243 <= n <= 10^12).
Usage: python3 abc_quality.py [LIMIT]   (default 10^7, about 10 s and 1 GB)
"""
import math
import sys

import numpy as np

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
N = LIMIT + 3

# log rad(m) for m < N, by a sieve over primes
lograd = np.zeros(N)
composite = np.zeros(N, dtype=bool)
for p in range(2, N):
    if not composite[p]:
        composite[p * p::p] = True
        lograd[p::p] += math.log(p)

n = np.arange(1, LIMIT + 1, dtype=np.int64)
# gcd(n, n+2) is 1 or 2, and n+1 is coprime to both, so log R(n) is the sum minus log 2 for even n
logR = lograd[n] + lograd[n + 1] + lograd[n + 2] - np.where(n % 2 == 0, math.log(2), 0.0)
quality = 2 * np.log(n + 1.0) / logR

print(f"n <= {LIMIT}: the five highest qualities")
for k in np.argsort(-quality)[:5]:
    print(f"  n = {n[k]:>9}  R(n)/n = {math.exp(logR[k] - math.log(n[k])):9.3f}  quality = {quality[k]:.4f}")
big = n >= 243
k = int(np.argmin(logR[big] - np.log(n[big])))
print(f"min R(n)/n over 243 <= n <= {LIMIT}: {math.exp(logR[big][k] - math.log(n[big][k])):.3f} at n = {n[big][k]}")
print(f"max quality over 243 <= n <= {LIMIT}: {quality[big].max():.4f}")
print(f"n with quality > 2: {int((quality > 2).sum())}")
