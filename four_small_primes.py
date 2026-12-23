"""Small primes for FOUR_CLOSURE.md. Check even the composite 3 mod 8 candidates."""
tested = 0
for p in range(3, 10**6+1, 8):
    if pow(2, p-1, p*p) == 1:
        raise ArithmeticError(p)
    tested += 1
print(tested, 'integers congruent to 3 modulo 8 through 1000000, no exceptions')
