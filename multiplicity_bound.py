"""Logarithmic bounds for the repeated part of W. Also runs the PR 30 checks."""
from loss_constant import Q, ln_bounds, sieve

if not __debug__:
    raise RuntimeError("Enable assertions")


def up(x):
    return ln_bounds(x)[1]


def low(x):
    return ln_bounds(x)[0]


limit = 2**17
assert low(limit) > 2 and (30*up(limit))**2 < limit
scale = 10**6
contributions = []
for p in sieve(limit):
    bound = up(30*Q(-(-up(p)*scale//1),scale))-low(p)/2
    if bound > 0:
        contributions.append((p,-(-bound*scale//1)))
u = 190000
fixed = up(3*10**7)+Q(9,2)*up(u)+up(10*u)
totals = []
for level in range(1,17):
    tail = sum(x for p,x in contributions if (p-1) % (2**(level+1)) == 0)
    twice = 2*(fixed+Q(tail,scale))
    cap = -(-twice//1)
    totals.append(cap)
    print("nu_2(h) >=", level, "log(W/product of excess primes) <", cap)
assert totals[0] <= 5390 and totals[-1] <= 174
assert 15*low(2**17) > 174
# With two excess primes we can instead use log W < 90 from PR 30.
pair = 2*(up(3*10**7)+Q(9,2)*up(3)+up(900)+2*(up(60)-1))
assert pair < 71
assert 44*low(5)+low(2) > 71
print("Two excess primes: log(W/product) < 71, nu_5(W) <= 44")
