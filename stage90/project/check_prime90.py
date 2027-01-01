"""Recompute the finite Fermat test with Python's exact modular powers.

For speed use an independent sieve of Eratosthenes. Lean checks a superset
of these candidates and does not rely on the Python computation.
"""
from math import isqrt

stop = 24_440_000
prime = bytearray(b'\x01') * stop
prime[:2] = b'\x00\x00'
for p in range(2, isqrt(stop - 1)+1):
    if prime[p]:
        prime[p*p::p] = b'\x00' * (1+(stop-1-p*p)//p)
count, squares, cubes = 0, [], []
for p in range(40_001, stop, 2):
    if not prime[p]:
        continue
    count += 1
    if pow(3, p-1, p*p) == 1:
        squares.append(p)
        if pow(3, p-1, p**3) == 1:
            cubes.append(p)
print(f"Primes checked = {count}, square hits = {squares}, cubic hits = {cubes}")
if cubes:
    raise SystemExit(1)
