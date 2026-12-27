"""Rational checks for LOCAL.md. Run with Python 3.9 or later."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def exp_bounds(r, terms=100):
    """Bound exp(r) by a partial sum and a geometric tail."""
    assert 0 < r < terms + 1
    term = total = Q(1)
    for k in range(1, terms + 1):
        term *= r / k
        total += term
    return total, total + term * r / (terms + 1 - r)


def log_below(n, cap):
    assert exp_bounds(cap)[0] > n


def log_above(n, floor):
    assert exp_bounds(floor)[1] < n


log_above(2, Q(69, 100))
log_below(2, Q(7, 10))
log_above(3, Q(1))
log_below(3, Q(11, 10))
log_below(Q(11, 10), Q(1, 10))

# x > 800 log 2, L/x < 1/100 + 2 log 2 / x.
x0 = 552
assert 800 * Q(69, 100) == x0
ratio = Q(1, 100) + Q(2, 800)
assert ratio == Q(1, 80)
assert Q(46, 100) - ratio / 2 > Q(45, 100)
assert Q(96, 100) - Q(5, 2) * ratio > Q(9, 10)
assert Q(96, 100) > 2 * ratio
assert Q(1, 5) - Q(1, 800) > Q(19, 100)
print("x > 552, L/x < 1/80, local gains > 0.45, 0.90 and 0.19 times x")

# Dependent case. For x >= x0, log(5x)/x decreases.
assert 4 + 4 * ratio < 5
log_below(5 * x0, Q(8))
log_above(5 * x0, Q(1))
assert ratio + Q(8, x0) < Q(45, 100)
print("dependent bases: L + log(5x) < 0.45 x")

# Cubic powers of log p arise after multiplying the valuation by log p.
assert 24 * 3 < 220 * Q(69, 100) ** 3
for degree in (1, 2):
    for f in range(1, degree + 1):
        assert degree % f == 0
        D = degree // f
        for p in (2, 3):
            factor = D**4 * ((p**f - 1) // (p - 1))
            assert factor <= (1 if degree == 1 else 16)

# The absolute values of the endpoint discriminants are at most 9 Z^2.
# For F(T)=(Z-W)T^2+3kWT-2W, compare coefficient vectors
# in the order Z^2, ZW, W^2 for both k.
for k in (-1, 1):
    assert (0, 8, (3 * k) ** 2 - 8) == (0, 8, 1)
assert 8 + 1 <= 3**2

# At U0, log(multiplier * U0) + 1/2 < cap in all three cases.
# max(log(multiplier * U)+1/2,11)^2/U decreases since 11 > 2.
for label, U0, multiplier, gain, coefficient in [
    ("pair fall", 2_000_000, 2, Q(45, 100), 440),
    ("square endpoint", 2_000_000, 2, Q(9, 10), 440 * 16),
    ("retained rise", 1_000_000, 4, Q(19, 100), 220),
]:
    cap = Q(158, 10)
    log_below(multiplier * U0, cap - Q(1, 2))
    assert cap > 11 > 2
    slack = gain * U0 - coefficient * cap**2
    assert slack > 0
    print(label, "cutoff", U0, "positive slack", slack)
print("PASS")
