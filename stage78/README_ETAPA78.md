# Stage 78 — joint interpolation, growth and a bound on the exponent pairs

This work continues [stage 77](../stage77/README_ETAPA77.md). The scope
is the inverse orientation of Cubic850.Family850. The main new Lean
theorem for the cubic case is [cubic78](Result78.lean). The analytic
results are in [Growth78](Growth78.lean) and [Box78](Box78.lean).
The argument giving a uniform cap on the pair of exponents is in
[BIVARIATE.md](BIVARIATE.md). It is a separate paper proof.

## Hypotheses and scope

The primes p and q satisfy p ≥ 5 and q ≥ 11. The natural exponents
satisfy a,c ≥ 3, 6 ∣ b, b > 0, d ≥ 5, r > 0, odd u ≥ 3 and t > 2u, with

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u.

Assume **c < a** and **p > 970000000000000** throughout the following
results. The latter is an explicit input. No upper bound on p is assumed.
The original reduction yields r = 1. Put T = t − u and
w = t log(3)/log(p), with natural logarithms.

These are restrictions on a family of two equations. The general
[three-position question](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/850.lean)
allows more general prime supports. No reduction of that full problem
to this family is asserted here.

## Results checked in Lean without Matveev

| Scope | Necessary condition | Main theorem |
|---|---|---|
| u = 3 | **6d > 95b** | [cubic78](Result78.lean) |
| b = 6 and u = 3 | **d ≥ 97** | [sixCubic78](Result78.lean) |
| u ≤ 15 | 200d + 54 > (335u + 784)b | [degree78](Degree78.lean) |
| w ≥ 784, any u | d > exp(0.835√w − 3) + 0.98w | [growth78](Growth78.lean) |
| b ≥ 392, any u | d > exp(0.835√(2b) − 3) + 1.96b | [exponential78](Growth78.lean) |

The exponential estimate eventually improves on the previous cubic
bound. Both bounds remain available near the transition.

### How the cubic proof works

Use y = 1 + 2^a p^b and choose the sign of z = ±3^(T/2) for which
z ≡ 1 modulo p^b. Then y ≡ 1 modulo p^b and y^3 z^2 − 1 = 2^c p^d.
The reversed Padé test in [Swap78](Swap78.lean) first gives
p^(8b) ≤ 25000000 z² max(y²,z²), also valid for the other odd u ≤ 15
with the corresponding shifted equation. In the cubic case the
ten-term polynomial of [Triangle78](Triangle78.lean) gives

    p^min(9b,d) ≤ 742612 max(y,|z|)^3.

It follows that 200d + 57 > 2181b. This supplies d ≥ 65 for the
next step (and d ≥ 67 for b = 6). Assuming 6d ≤ 95b, put
h = d log(p)/95, x = log(y) and v = log|z|. Then [setup78](Setup78.lean)
gives

    10.05h ≤ x,   6h ≤ v,   3x + 1.96v ≤ 95.033h.

Cover x/h by the eight intervals with successive endpoints
10.05, 12.7, 14.6, 15.665, 16.4, 18.3, 20.6, 26, 28.
For each interval choose a polynomial F in y and z with distinct
exponents 3j−2i for the monomials y^i z^j. With s = yz, the monomials
become s^(3j−2i) on y³z² = 1. The interpolation coefficients are
proportional to the reciprocals of the products of differences of
these exponents. The exact integer certificate has the form

    s^m F = (y^3 z^2 − 1) R + (s − 1)^k Q(s).

The k values in interval order are 16, 15, 16, 15, 16, 14, 15, 14.
Since p does not divide s we have p^min(kb,d) ∣ F. Since 3 ∣ y and
27 ∣ z, the constant term prevents vanishing modulo 3, 9 or 27,
depending on the polynomial. Finally each monomial has logarithmic
height ≤ C h. The coefficient sum S satisfies S³ < p², except that
the fourth interval uses the sharper S^15 < p^8. In every case
log(S) + C h < min(kb,d) log p. This contradicts the divisibility.
All eight identities and bounds are verified in Lean, including
the signs and common endpoints. The generator is [makeJoint78.py](makeJoint78.py).

### The exponential determinant

Take v = √w ≥ 28, E = exp(0.835v − 3) and L = 1 + E/w.
The parameters in [plan78](Plan78.lean) are

    W = ceil(1.2v),   H = ceil(0.79v),   K = floor(t/W),
    k = 25v,   R = 1.002W,   D = 1.615,   F = E/2.

Here 31w ≤ t. The logarithm of F is linear in v, which allows the
normalized real upper bound to stay below the strengthened lower
bound 5W²/8 − W − W/k of stage 76. The determinant forces
L t log 3 < c log 2 + d log p. Absorbing the binary contribution
by 50c log 2 ≤ T log 3 gives the stated result. This proof works
on the entire half-line w ≥ 784.

## Bounds using Matveev as an explicit Lean premise

The proposition [MatveevQThree78](PrimeMatveev78.lean) specializes
E. M. Matveev, [Izvestiya Mathematics 64 (2000), Theorem 2.1](https://doi.org/10.1070/IM2000v064n06ABEH000314)
to three positive integer bases greater than one over the rationals.
Here n = 3, D = κ = 1 and Aᵢ = log of the corresponding integer.
The weighted coefficient parameter uses the last logarithm.
The proof of Matveev's theorem itself is external. Lean verifies the
independence of log 2, log 3, log p, the specialization to the shifted
equations and the subsequent constants with that premise.

For arbitrary u, [anyDegree78](AnyDegree78.lean) and
[shiftLimit78](ShiftLimit78.lean) give

    d < u (361000000000 + 13350000000 log u),
    (400t)^2 < p,    (100·2^c)^2 < p,
    2b ≤ w < (40 + 2.52 log log p)^2.

For u ≤ 15, [degreeUpper78](Upper78.lean) gives d < 396680000000u.
The following bounds follow from [box78](Box78.lean) by eight rational
plans and the exponential estimate. The transfer from the degree bound
alone also has its own statement, boxFromDegree78.

| u | 3 | 5 | 7 | 9 | 11 | 13 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Strict upper bound on w | 1128 | 1164 | 1188 | 1212 | 1224 | 1236 | 1248 |
| Largest b allowed by 2b ≤ w and 6 ∣ b | 558 | 576 | 588 | 600 | 606 | 612 | 618 |

## Paper proof and the outer set of exponent pairs

[BIVARIATE.md](BIVARIATE.md) gives a separate argument for **bu < 18w**
without invoking Matveev. With the Matveev input and the preceding
estimates, its rectangular and triangular interpolation arguments yield

    bu ≤ 1674,    u ≤ 279,    b ≤ 558,    w < 1502,    d < 122000000000000.

There are [628 pairs](candidates78.csv) with b positive and divisible
by six, u odd and at least three, and bu ≤ 1674. This counts an outer
set. It does not show that any of its members satisfy the equations.

The derivation of the product bound for arbitrary u is **not formalized**.
[Global78.lean](Global78.lean) verifies the transfer to w < 1502 from
the intermediate degree cap d < 147000000000000. It also checks the list
length and membership given the bound bu ≤ 1674. The Python block at
the end of the note reproduces the scalar bounds with rational arithmetic.
The polynomial identities used for the cubic conclusion are independent
of the paper proof.

## Reproduction

Use Lean 4.24.0 and Mathlib v4.24.0. Unpack
`research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip` from the
repository and locate the directory containing Finitud850.lean.

    lake env bash /path/to/repo/stage78/verify78.sh /path/to/Residuo15_850

The default rebuilds transitive project imports. The recorded
[run](verification.log) used `--reuse` for precompiled earlier dependencies.
It regenerated the three groups of numerical certificates and the CSV,
compiled all new Lean sources in a fresh directory, and audited public
theorem dependencies. It does not certify the text of the bivariate note.
