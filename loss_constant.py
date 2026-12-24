"""Exact upper certificate for the prime product in FINITE_LOSS.md."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def ln_bounds(x):
    """Enclose ln(x) for rational x >= 1 using 2*atanh(z)."""
    assert x >= 1
    x = Q(x)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    z = (x - 2**k)/(x + 2**k)
    assert 0 <= z <= Q(1, 3)
    s = 2*z*(1 + z*z/3 + z**4/5)
    err = 2*z**7/(7*(1-z*z))
    return k*LN2_LOW+s, k*LN2_HIGH+s+err


def sieve(limit):
    prime = bytearray([1])*limit
    prime[:2] = bytes(2)
    for n in range(2, isqrt(limit-1)+1):
        if prime[n]:
            prime[n*n:limit:n] = bytes(1+(limit-1-n*n)//n)
    return [p for p in range(5, limit, 4) if prime[p]]


z0 = Q(1, 3)
s0 = sum(2*z0**j/j for j in range(1, 16, 2))
LN2_LOW, LN2_HIGH = Q(693147, 10**6), Q(693148, 10**6)
assert LN2_LOW < s0 < s0+2*z0**17/(17*(1-z0*z0)) < LN2_HIGH
power = Q(23, 50)
limit = 2**19
low, high = ln_bounds(limit)
assert power*low > 1 and (30*high)**50 < limit**23
print("Monotone tail certified from", limit)
primes = sieve(limit)
print("Primes congruent to 1 mod 4 below cutoff:", len(primes))
scale = 10**6
total = count = 0
for p in primes:
    low, high = ln_bounds(p)
    # Round up the inner logarithm to keep the outer arguments small.
    upper = Q(-(-high*scale//1), scale)
    excess = ln_bounds(30*upper)[1]-power*low
    if excess > 0:
        count += 1
        total += -(-excess*scale//1)
print("Positive upper contributions:", count)
print("Sum bounded by", total, "/", scale)
assert total < 7400*scale
u = 190000
assert ln_bounds(3*10**7)[1]+Q(9,2)*ln_bounds(u)[1]+ln_bounds(10*u)[1]+7400 < Q(u,25)
assert Q(11,2*u) < Q(1,25)
print("Final contradiction and derivative certified from log W =", u)
assert ln_bounds(3*10**7*3**5*10*225*90**3)[1] < 45
print("Two-prime product contradiction certified from log W = 90")
