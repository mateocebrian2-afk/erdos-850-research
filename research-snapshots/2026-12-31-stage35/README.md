# Stage 35 — rigorous fixed-point verification for descending u=15

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).

This snapshot extends stage 34 (PR #132, merged into main). The result is the
unconditional exclusion of the existing predicate `Baja23 p q a b c d t 15`
for the descending orientation. This predicate is **not the original Erdős #850
statement**, and other branches are not excluded by this work.

## Verified reductions inherited from stage 34

The previously pending `Techo34.lean`, `Cierre34.lean`, and
`CheckParams34.lean` have now compiled without sorryAx. The axiom logs are
included here. The theorem `Corners34.exclusion15_from_checks` links the
two finite certificate families (40 corners in stage 33, 64 in stage 34)
to the contradiction. Stage 32 is already unconditional for the high region.

## New generic certified arithmetic kernel

`Core35.lean` defines a fixed-point scale S=10^40. For z=a/b (b>0, |z|≤1),
let

    P_0 = S, P_1 = floor(S a / b)
    P_(m+2) = floor(2 a P_(m+1) / b) - P_m.

The Euclidean-division error is less than one unit. By induction the error
of P_m compared with S T_m(z) is at most 3^m. This rigorous bound applies
to **any number of Chebyshev moments**. The kernel computes all moments
once per node using a vector of integer recurrence values.

`Affine35.lean` presents the exact affine sequence x+k y with numerator
x.num*y.den+k*y.num*x.den and a common positive denominator x.den*y.den.
`Envelope35.lean` expresses each score as a scaled integer, with one
positive denominator shared between the seven rows. The additive error
uniformly dominates all row errors:

    E(l) = (sum_{k,d} |l[k,d]|) 3^M / (100000 S).

The maximum with zero preserves the error bound. `Quadrature35.lean`
sums all weighted integer maxima and divides only once per column; E(l)
is paid for every trapezoid. The proof covers all nodes without assuming
their values are exact fixed-point numbers.

`Adapter3335.lean` and `Adapter3435.lean` prove equivalence of the exact
affine mesh and the original rational definitions, verify the Chebyshev
domain at all interval endpoints, and prove `total_rapid`, a rigorous
upper bound on the original totals. `ErrorSize35.lean` proves that E is
less than 10^-29 for stage 33 and less than 9*10^-17 for stage 34.
`Cache35.lean` and `Cache3335.lean` prove that materializing coefficient
tables as vectors preserves the bound exactly. Nothing is trusted about
floating-point operations or the optimizer.

The `Rapid34_*.lean` and `Cached33_*.lean` modules are
independently executable native_decide checks. `Final35.lean` assembles
the results. All 104 native corner inequalities and the final assembly
have now compiled, with no sorryAx. The expanded theorem
`Cubic850.N35.no_descending15` is verified in `Statement35.lean`. See
`verification-status.txt` for the detailed record.

## Reproduce

Lean 4.24.0 and Mathlib v4.24.0, with all stage 32–34 dependencies in LEAN_PATH.
Run `bash verify35.sh`. The finite checks use Lean's native_decide
(Lean.ofReduceBool and Lean.trustCompiler); the general error lemmas are
proved without these computational axioms. No new custom axiom or sorry
is introduced.

The native checks may take several minutes per interval. They are split
into independent modules to allow parallel compilation.

## Expanded conclusion

For prime p>=5 and q>=11, natural exponents a,c>=3, b>0 with 6|b,
5<=d<b, and t>30, the simultaneous equations

    2^a p^b + 1 = 3q
    2^c p^d + 1 = 3^t q^15

are impossible. The Lean statement `no_descending15` has precisely these
hypotheses. It is unconditional relative to this arithmetic region.

## Axiom audit

`#print axioms Cubic850.N35.exclusion15` and
`#print axioms Cubic850.N35.no_descending15` list exactly propext,
Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, and Quot.sound.
No sorryAx is present. This is native Lean certification, not a pure
kernel-only reduction of all large integer comparisons.
