#!/usr/bin/env python3
"""Exact numerical margins for TWO85.md and THREE85.md.

Run with Python 3 and the standard library. The checks use rational
arithmetic throughout. The ratios shown are
the smaller over the larger side of the final rational comparison,
rounded up. In some rows we compare equivalent exponentiated values.
The reductions to the endpoints are given by the derivative signs below.
This diagnostic does not check the algebraic rank and nonvanishing proofs.
"""

from fractions import Fraction as Q
from math import factorial

count = 0
identities = 0


def lt(label, left, right):
    """Check strict inequality on nonnegative exact rationals."""
    global count
    if not all(isinstance(z, (int, Q)) for z in (left, right)):
        raise TypeError(label)
    if not 0 <= left < right:
        raise ArithmeticError((label, left, right))
    ratio = Q(left) / Q(right)
    scale = 10**12
    upper = -((-ratio.numerator * scale) // ratio.denominator)
    whole, digits = divmod(upper, scale)
    count += 1
    print(f"{count:02d}  {whole}.{digits:012d}  {label}")


def equal(label, left, right):
    """Check exact coefficients used before applying a strict bound."""
    global identities
    identities += 1
    if not all(isinstance(z, (int, Q)) for z in (left, right)):
        raise TypeError(label)
    if left != right:
        raise ArithmeticError((label, left, right))


def exp_bounds(x, n=16):
    # For 0 < x <= 1, each ratio after the first omitted term is
    # at most x/(n+2), hence the geometric upper bound.
    x = Q(x)
    if not 0 < x <= 1:
        raise ValueError(x)
    lower = sum(x**j / factorial(j) for j in range(n+1))
    first = x**(n+1) / factorial(n+1)
    return lower, lower + first / (1 - x / (n+2))


def log_bounds(x, n=20):
    # log x = 2 atanh(y), y = (x-1)/(x+1).
    # All omitted terms have denominator at least 2n+1.
    x = Q(x)
    if x <= 1:
        raise ValueError(x)
    y = (x-1) / (x+1)
    lower = 2 * sum(y**(2*j+1) / (2*j+1) for j in range(n))
    tail = 2 * y**(2*n+1) / ((2*n+1)*(1-y*y))
    return lower, lower + tail


def decreasing_ratio(x0, shift, power, exp_lower):
    # d/dx log((x+shift)^power exp(-x)) = power/(x+shift) - 1.
    if not 0 < power < x0 + shift:
        raise ValueError((x0, shift, power))
    return Q(x0 + shift)**power / exp_lower


print("Ratios compare rational certificates, rounded upward to 12 places.")
print("Logarithmic bounds may use exponentiated values in the comparison.")
print("        Ratio ceiling  Inequality or quantity bounded")
print("Series estimates and shared hypotheses")
P0 = 30_000_000
L2, L3 = 45, Q("45.97")
h2, h3 = 45, 46
mu = Q("0.99")
e_lo, e_hi = Q("2.71828"), Q("2.71829")
lt("2.71828 < exp(1)", e_lo, exp_bounds(1)[0])
lt("exp(1) < 2.71829", exp_bounds(1)[1], e_hi)
lt("2.63 < exp(0.97)", Q("2.63"), exp_bounds(Q("0.97"))[0])
d2 = e_lo**45
d3 = 9 * 10**19
lt("9 * 10^19 < exp(45.97)", d3, d2 * Q("2.63"))
l2_lo, l2_hi = Q("0.693"), Q("0.694")
l3_lo, l3_hi = Q("1.098"), Q("1.099")
lt("0.693 < log 2", l2_lo, log_bounds(2)[0])
lt("log 2 < 0.694", log_bounds(2)[1], l2_hi)
lt("1.098 < log 3", l3_lo, log_bounds(3)[0])
lt("log 3 < 1.099", log_bounds(3)[1], l3_hi)
lt("log 6 < 1.8", l2_hi+l3_hi, Q("1.8"))
lt("log P0 < 18", P0, e_lo**18)
lt("log(3000000) < 15", 3_000_000, e_lo**15)
lt("log(1000000) < 14", 10**6, e_lo**14)
# For P >= P0 the quantities (a+b log P)/P for a,b >= 0 decrease,
# as log P > 1. Also 1/P decreases, giving h <= L+1 < P.
lt("exp(1) < P0", e_hi, P0)
lt("0.83 + 1/P0 < 1", Q("0.83")+Q(1,P0), 1)
lt("gcd exclusion requires 1/4 < 0.3", Q(1,4), Q("0.3"))

print("TWO85. Rational bases and dimensions")
slope = decreasing_ratio(L2, 4, 2, d2) / mu
tiny = Q(1,10**8)
lt("T/(MP) < 10^-8", slope, tiny)
lt("sigma(X)/(HP) < 2.02 for alpha nonzero",
   1 + 1/mu + tiny*l2_hi, Q("2.02"))
lt("sigma(X)/(HP) < 1.01 for alpha zero", 1 + tiny*l3_hi, Q("1.01"))
lt("sigma(Y)/H < 0.7 for alpha zero", l2_hi, Q("0.7"))
lt("E/(MP) < 1.46", 1/(mu*l2_lo), Q("1.46"))
H2 = 1000*h2
W2 = 5*h2
J0 = 200*H2
lt("rounding slack for R exceeds 1", 1, Q("0.01")*W2*H2*P0)
coef_N = Q("1.001") * 10**12
lt("N/(h^4 P) < 1.001 * 10^12", Q("200.01")*200*5**2*1000**2, coef_N)
upper_N = coef_N * decreasing_ratio(L2, 1, 4, d2)
lt("3J/(dP) < 0.097 < 0.10", Q(3,4)*upper_N, Q("0.097"))
lt("600 H^2 < 0.99d", 600 * 1000**2 * decreasing_ratio(L2, 1, 2, d2), mu)
lt("M(R+1.46 VP)/(d h^2 P) < 3000000",
   (Q("200.01")+Q("1.46")*200)*5*1000, 3_000_000)
lt("log(3000000) + 3 log P < 0.17 P", 15 + 3*18, Q("0.17")*P0)
lt("N > 10^6", 10**6, (200*W2*H2)**2 * P0)
lt("J=N/4 > 100", 100, Q(10**6,4))
lt("WVH/M <= N/(200 PM) < 1", upper_N, 200*mu)

print("TWO85. Entry bounds and rank")
for tag, a, b, c in [
    ("nonzero", Q("2.02"), Q("1.8"), tiny),
    ("zero", Q("1.01"), Q("0.7"), Q("1.46")),
]:
    lt(f"b0(1+c0) < 1.81 for alpha {tag}", b*(1+c), Q("1.81"))
    lt(f"x/J < 0.07 for alpha {tag}", 4*b*(1+c)/200, Q("0.07"))
    lt(f"denominator cost/J < 0.077 for alpha {tag}", 4*(a+b)/200, Q("0.077"))
lt("e(MA+K)/(dK) < 1", e_hi*(Q("2.46")/J0 + 1/d2), 1)
lt("prefactor exponent/J < 1", Q("0.077")+Q(4,5), 1)
lt("rank/N < 0.27", Q(1,W2)+Q(1,4), Q("0.27"))
# (1+log N)/N decreases for N > 1.
lt("(1+log N)/J < 0.10", 4*(1+14), Q("0.10")*10**6)

print("THREE85. Dimensions and size of the field")
klo, khi = 200_000_000, 200_000_001
v0, w0 = 100_000, 4
lt("ceiling L is at least 46", h3-1, L3)
lt("rounding slack for K exceeds 1", 1, (khi-klo)*h3**5*P0)
lt("rounding slack for I exceeds 1", 1, Q("0.001")*klo*h3**4*P0/300)
six = decreasing_ratio(L3, 1, 6, d3)
lt("J/(dP) < 0.03", khi*six, Q("0.03"))
lt("3V < 0.99d", 3*v0*decreasing_ratio(L3,1,2,d3), mu)
lt("30 log P < 0.17 P", 30*18, Q("0.17")*P0)
lt("K/P^8 < 1", khi, P0**2)
lt("I/K < 1", Q("1.001"), 300*h3)
lt("2I^2/P^30 < 1", 2, P0**14)
lt("2WV/P^5 < 1", 2*w0*v0, P0)
lt("E+T < 2dP by the smaller logarithm", 1/l2_lo, 2)
lt("N/P^20 < 1", 4, P0**2)
lt("J/P > 1", 1, klo*h3**6)
lt("J > 100", 100, P0)
lt("(log N+1)/J < 0.1", 20*18+1, Q("0.1")*P0)
equal("I contribution to X+Y", 4*Q("1.001"), Q("4.004"))
equal("WV contribution to X+Y", Q(4*w0*v0,klo), Q("0.008"))
lt("(4dI+4WVdP)/(dK) < 1/4",
   (4*Q("1.001")/300 + Q(4*w0*v0,klo))/h3, Q(1,4))

print("THREE85. Interpolation and extraction of a short relation")
lt("I^2 V/K^2 > 1", 300**2, v0)
lt("I/rho >= K/(300h)^2 > 2", 2*300**2, klo*h3**3*P0)
lt("VB/(2rho) > 3", 3*2*300, v0*h3)
# With m occupied levels and m>3, m/(m-1) <= 4/3.
lt("consecutive-gap coefficient below 3", 2*Q(4,3), 3)
lt("(2d I B + 3rho(E+T))/(d P^30) < 1", Q(2,P0**14)+Q(1800,P0**28), 1)
lt("900h < 1000 L", 900*(L3+1), 1000*L3)

print("THREE85. Entry bounds and rank")
equal("I contribution to x/J", w0*Q("3.6"), Q("14.4"))
equal("V contribution to x/J", Q(2*w0**2*v0,klo), Q("0.016"))
equal("coefficient of h^6 in 2W^2V", 2*w0**2*v0, 3_200_000)
lt("x/J < 0.07", w0*Q("3.6")*Q("1.001")/300 + Q(2*w0**2*v0,klo), Q("0.07"))
lt("2W^2 V < 0.99d", 2*w0**2*v0*six, mu)
lt("3J/(dP) < 0.3", 3*Q("0.03"), Q("0.3"))
lt("d/4 > 1", 4, d3)
lt("e/4 < 1", e_hi, 4)
lt("rank/N <= (1+1/h)^2/4 < 0.27", Q((h3+1)**2,4*h3**2), Q("0.27"))

print("Shared Taylor estimate and determinant comparison")
lt("exp(2.6)^5 = exp(13) < 14^5", e_hi**13, 14**5)
lt("0.07 < 1/2 for the exponential series tail", Q("0.07"), Q(1,2))
# exp(14 x) / 14^J <= exp(-(2.6 - 14 * 0.07) J).
decay = Q("2.6") - 14*Q("0.07")
equal("next term exponent", decay, Q("1.62"))
equal("Taylor margin exponent", decay-Q("1.55"), Q("0.07"))
equal("approximating matrix exponent", 1+Q("0.07"), Q("1.07"))
equal("error matrix exponent", Q("1.55")-1, Q("0.55"))
lt("3-0.07 > 1.62 for the perturbation", decay, 3-Q("0.07"))
lt("4 < 1 + (1.62-1.55) J <= exp(0.07 J)", 4, 1+(decay-Q("1.55"))*100)
saving = Q("0.73")*Q("0.55") - Q("0.27")*Q("1.07")
equal("determinant saving", saving, Q("0.1126"))
lt("determinant saving exceeds 0.11 NJ", Q("0.11"), saving)
lt("factorial and row-choice cost below the saving", Q("0.10"), saving)
print(f"PASS. {count} strict inequalities and {identities} identities checked with exact rational arithmetic.")

