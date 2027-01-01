# Stage 73 — simultaneous 2-adic/p-adic noncollision

2027-01-01. Successor to stage 72 (PR #168).

## Result

Both targeted charts **(b,u,d)=(6,3,83) and (6,3,85) are excluded**.
The contradiction does not need to assume either order multiplier,
although their rigidity suggested the attack. The exact analytical
theorem Stage73.exclude83or85_73 uses only standard Lean axioms.

More generally, on the inherited b=6 inverse low-height sector,
the previous refined gap inequality in stage 71 improves to

    72+u-1 < d-6u+e(u),

with e(3)=1, e(5..13)=2, e(15)=3. Thus **26 additional charts**
are excluded: 168 -> 142. Restricting the already certified
order-multiplier list from stage 72 to these surviving charts
gives 1083 pairs (from 1180), not actual solutions. The new
analytic restriction adds no assumption on the order multipliers.

## Key new idea

Let P=p^6, U=2^a, T=t-u and Z=3^(T/2). The inherited t,u odd
condition gives T even. For the scaled half-inverse polynomial

    S=S_k(PU),  M=262144,

the stage-70 polynomial identities give

    P^k | (MZ)^2-S^2.

Choose epsilon in {+1,-1} so that Z≡epsilon (mod p).
The factor MZ+epsilon S is prime to p, hence

    P^k | MZ-epsilon S.

Previously, the proof selected the parity of k so that epsilon S
was negative. This lost one full p-adic digit for one sign.
The new argument does not require the sign of this residue.

The inherited structural assumption a>=5 is used here. Every
nonconstant term of S is divisible by M*2^(a-1). This is proved
by the exact finite baseline divisibilities

    M*16 | C_j*32^j           (1<=j<10),

for the scaled polynomial coefficients C_j, followed by multiplication
by 2^(a-5). Therefore S≡M modulo M*2^(a-1).

If the potentially small cancellation MZ=epsilon S actually occurred,
then 2^(a-1) | epsilon Z-1. Squaring gives 2^a | Z²-1. But the
actual shifted equation

    Z²(1+UP)^u = 1+2^c p^d

would then imply 2^a | 2^c p^d, impossible since c<a and p is
an odd prime. Both exact cancellations are thus impossible.

Whenever the digit bounds give |S|<P^k/2, MZ-epsilon S is a
nonzero multiple of P^k and is greater than -P^k. Consequently
it is positive, at least P^k, and P^k<2MZ. This works at the
**same depth k for either local sign**, even if MZ and epsilon S
have the same real sign.

* For U<=p choose depth k=6 for both signs: p^72<(2M)^2 3^T.
* For 32U<=p choose depth k=7 for both signs: p^84<(2M)^2 3^T.
* In the other branch, use 32U>p and the sharp upper bound
  U^(u-1)3^T<p^(d-6u), exactly as in stage 71, retaining
  the coefficient budget (2M)^2 32^(u-1)<p^e(u).

These imply the refined gap inequality and exclude both d=83 and
d=85 directly. The a>=5 premise is the explicit inherited
algebraic reduction (positive_core, Finitud850.lean).

## Verification

Four new modules compiled with Lean 4.24.0 and Mathlib v4.24.0
against the source-built stage-70/71 dependencies. The digit
baseline bounds, collision contradiction, common-depth root
bound, refined gap and direct exclusion of d=83/85 depend only on
standard axioms [propext, Classical.choice, Quot.sound].
Native_decide is used only for the separate frontier cardinality
and list check (not for the direct theorem).

Independent exact CSV filtering: check73.py verifies 168->142
and restricts the previous order-multiplier list 1180->1083.
Sources, compiler reports and reproduction script included.
This closes the stated restricted exponent charts, not general
Erdős #850. No main-branch change or EPaD submission.
