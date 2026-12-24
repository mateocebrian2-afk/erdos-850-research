"""Finite inequalities for Section 4, using only integers and rational numbers."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def exp_interval(x):
    term = total = Q(1)
    for k in range(1, 301):
        term *= Q(x)/k
        total += term
    assert 0 < x < 301
    return total, total+term*x/(301-x)


# Any prime k*2^53+1 passes every test. No primality claim for k=20.
left = [k for k in range(1, 51)
        if all(pow(a, k*2**53, k*2**53+1) == 1 for a in range(2, 20))]
assert left == [20]
assert 2*(20*2**53+1)*(51*2**53+1) > exp_interval(81)[1]
assert 2**53 > exp_interval(36)[1]
print("Multipliers through 50 not excluded by Fermat:", left)
assert 3**9 < 141**2
assert Q(14,10)*30**4*Q(51,10) < 6000000
assert 1800*81 < exp_interval(Q(2,5)*81-1)[0]
assert 600*108**2 < exp_interval(107)[0]
assert 6000000*141*Q(17,5)*225*81**3 < exp_interval(Q(81,2))[0]
assert 6000000*4**5*4*108*1080**3 < exp_interval(54)[0]
assert (Q(5,4)**5)*Q(4,3)*1080 < exp_interval(18)[0]
print("Two excess primes excluded for s >= 52")
print("Three or more excess primes excluded for s >= 52")
