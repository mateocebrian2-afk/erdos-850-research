# Stage 71 — stronger signed root and two-power order restrictions

2027-01-01. Successor to stage 70 (PR #166).

## Main result

The 188 remaining b=6 charts are reduced to **168** by a new
unconditional inequality within the inherited low-height sector:

    60+u-1 < d-6u+e(u),

where e(3)=1, e(u)=2 for 5<=u<=13, e(15)=3. The 20 eliminated
charts are certified by Stage71.refinedGap71 and Stage71.frontier71.
The surviving 168 have a further split: 107 satisfy d-6u<=118,
61 have larger gap. These are possible exponent tuples, not solutions.

All hypotheses are explicit: p prime > 970000000000000, b=6,
2^a<=p, c<a, t,u odd, 3<=u<=15, u<t, inherited d>=6u+59,
and the two original equations. The remaining69/70 predicates are
the exact definitions inherited from the preceding proof.

## Strengthened square-root restriction

Let P=p^6, U=2^a, T=t-u and Z=3^(T/2).
Instead of rounding the root bound to an integer power of p, retain

    p^(2*6*k) < (2*262144)^2 * 3^T,

with the alternating truncation's sign chosen by Z mod p.

For U<=p/32, truncation through degree six fits: the maximum doubled
coefficient at j=6 is 665638400 < 32^6, so both a depth-six positive
residue and a depth-seven negative residue are valid. Hence
p^72 < (2M)^2 3^T < p 3^T and d-6u>71.

For U>p/32, the usual depth-six or depth-five truncation instead
gives p^60 < (2M)^2 3^T. Keep the extra positive factor in the
original equation, U^(u-1)*3^T < p^(d-6u), which follows from c<a
and T>0. Multiplication by (32U)^(u-1)>p^(u-1) gives

    p^(60+u-1) < (2M)^2 32^(u-1) p^(d-6u).

The coefficient is less than p^e(u), by exact integer comparisons.
Both branches establish the stated new gap inequality.

## Fourth and eighth roots

RootCore71.lean proves prime-power cancellation for every power
of two when two residues agree modulo p and are nonzero. No
unproved p-adic root extraction is assumed.

HighPolynomial71.lean gives integer polynomial identities for
scaled approximants to (1+x)^(-u/4) and (1+x)^(-u/8), with common
scale M=3932160. The approximants are squared and compared to
the lower-order exact polynomial, avoiding a large symbolic expansion.
HighTail71.lean proves all shorter truncation congruences and their
signed bounds.

When m=4 or 8 divides T and Z=3^(T/m)≡±1 (mod p), choose depth
6 or 5 according to the sign. We obtain

    m*30 < d-6u + m/2.

Hence, if 4|T and d-6u<=118, the fourth root is necessarily primitive
of order 4 and its square is -1. If 8|T and d<195+7u, the eighth
root cannot have order 1 or 2; its order is 4 or 8.

OrderRestriction71.lean transfers these restrictions to the
entire inherited power-of-two divisor of T. Under the established
structural premise 2^(c-2)|T, c>=3, and d<195+7u, it proves

    2^(c-3) | p-1,
    d-6u<=118  ->  2^(c-2) | p-1.

In particular the stronger congruence applies to the 107 small-gap
charts. These are genuine extra restrictions on possible p; they
are not counted as eliminating whole charts.

## Verification

Lean 4.24.0 and Mathlib v4.24.0. The five stage-70 modules were
rebuilt from the public exact sources; the seven stage-71 modules
then compiled in the same environment. The analytic and order
theorems use only standard Lean axioms (no sorryAx); only finite
counts use native_decide. The exact generator, logs, independently
filtered survivor CSV and reproduction script are included.
No claim of a general Erdős #850 solution or a fresh rebuild of
the earlier large determinant DAG. No change to main or external
submission.
