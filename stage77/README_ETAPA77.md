# Stage 77 — height beyond two thirds and a cubic degree bound

This work concerns the inverse branch of Erdős #850 in the original
[Cubic850.Family850](../stage75/README_ETAPA75.md). It builds on the
[ternary determinant of stage 76](../stage76/README_ETAPA76.md).

## Hypotheses

The parameters are natural numbers. The primes p and q satisfy p ≥ 5
and q ≥ 11. We have a,c ≥ 3, 6 divides b, b > 0, d ≥ 5, r > 0,
u odd, u ≥ 3 and t > 2u. The equations are

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u.

We impose **c < a** and **p > 970000000000000** throughout the results
below. The latter remains explicit. The first group also requires u ≤ 15.
No bound on p from above is used.

## Uniform result for 3 ≤ u ≤ 15

[Result77.lean](Result77.lean) contains the main corollaries.
Write U = 2^a. Theorems inverse77 and exponent77 give

    U^40 > p^(27b)
    200d > (335u + 392)b.

The previous height exponent was 2b/3. The difference is b/120.
For b ≥ 24, near77 proves U > p^(b−1) and 50(d+u) > (100u+98)b.
For b ≥ 72, highBinary77 gives U > p^b.

The stronger bounds below are verified by [height77](Height77.lean).
The entries are exponents E such that U > p^E. In Lean they are
stored as integers 100E, with U^100 > p^(100E).

| b | u=3 | 5 | 7 | 9 | 11 | 13 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 6 | 4.05 | 4.37 | 4.60 | 4.76 | 4.21 | 5 | 5 |
| 12 | 9 | 10 | 10 | 10 | 10 | 10 | 10 |
| 18 | 16 | 15 | 16 | 16 | 16 | 16 | 16 |
| 24 through 66 | b−1 | b−1 | b−1 | b−1 | b−1 | b−1 | b−1 |
| 72 and above | b | b | b | b | b | b | b |

These are sufficient bounds. The table makes no optimality claim.

## Growth for b ≥ 42 without an upper bound on u

Write D(b) for [scale77](Growth77.lean). Theorems high77 and degree77 give

    (U p^b)^u > p^D(b)
    25d > 25D(b) + 49b.

| b | D(b) |
|---|---:|
| 42 ≤ b < 48 | 4b |
| 48 ≤ b < 54 | 6b |
| 54 ≤ b < 60 | 12b |
| 60 ≤ b < 72 | 18b |
| 72 ≤ b < 84 | 40b |
| 84 ≤ b < 132 | 66b |
| 132 ≤ b < 390 | 4b² |
| b ≥ 390 | 88b³ |

In particular cubic77 proves **25d > 2200b³ + 49b** for b ≥ 390.
The proof of this estimate does not need the finite Padé table.

## Mechanism

Let w = t log(3)/log(p). The inherited half-power inequality gives
w ≥ 2b. If a determinant plan is feasible with ratio L, the second
equation forces L t log(3) < c log(2) + d log(p), hence

    (L−1)w log(p) < u log(q).

We certify 16 rational plans with the improved row and column estimates
of stage 76 for 84 ≤ w ≤ 6000. Beyond 6000 the original grande21 applies.
The resulting piecewise multiplier is nondecreasing. Evaluating it at
2b gives the table D(b). The binary factor 2^c is absorbed by the
bound (2^c)^50 ≤ 3^(t−u) from the earlier argument.

For b ≤ 66, assume a tentative upper height U ≤ p^e. Set S = (b+e)u.
The same determinant bounds yield d < cut77(S) + S. Together with
75d > (125u + 147)b and d ≡ ±1 modulo 6, this leaves intervals that
the Padé tests can handle. The 77 choices of (b,u) use 101 interval
certificates. For b = 6 the fractional estimates use (2^c)² < p,
an exact coefficient bound after extracting a power of two, and
integer powers 100 and 200 to avoid rounding the exponents.
All interval endpoints, coefficient identities and size bounds are
checked inside Lean.

## Reproduction and limits

Use Lean 4.24.0 with Mathlib v4.24.0. Extract the repository file
`research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip`.
Pass the directory containing Finitud850.lean to the script.

    lake env bash /path/to/repo/stage77/verify77.sh /path/to/Residuo15_850

The default rebuilds the transitive project imports. The recorded
run used `--reuse` for dependencies built earlier in the same workspace.
All stage 77 modules were built in a new directory. The script regenerates
the rational plans and all three case files, compares the results byte for
byte and checks the public theorem axiom reports. See [verification.log](verification.log).
Run the corresponding scripts in stages 75 and 76 for their complete audits.

The estimates are necessary conditions. Heights and degrees above these
bounds remain open. No unrestricted solution of Erdős #850 is claimed.
