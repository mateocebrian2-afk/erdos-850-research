# Stage 69 — exact adaptive determinant sieve on 482 exponent charts

2027-01-01. Successor to stage 68 (PR #164).

## Result

Using the explicit inherited assumptions of Stage68.finiteLowHeight68,
and the additional published Bennett-based gcd(d,u)=1 condition from
stage 61, the 482 candidate (b,u,d) tuples are reduced to **264**:
233 for b=6 and 31 for b=12. Thus 218 exclusions, including all
b=12,u=3 and b=12,u=5 candidates. This is a restriction on exponent
charts, not a proof of existence or exclusion of all p,a within the
remaining charts, nor a solution of general Erdős #850.

Stage69.frontier69 and Stage69.noBlock69 prove the exclusion and
remaining-list membership in Lean. The only native_decide in the
final result is the separate finite cardinality theorem. All analytic
plans use exact rational inequalities; no floating point result is
assumed or used as proof. In particular, Matveev and the original
general-problem reduction are not claimed here. The inherited prime
threshold and ternary dichotomy are still explicit premises.

## Sharp chart-specific interval

Write T=t-u, w=t log(3)/log(p), S=u(b+1).
The negative p-tail at depth b implies p^(b²)<2*3^T, hence
p^(b²)<3^t. From the original equations and the shift bound
3^T<p^(d-bu), we obtain

    max(b²,d-S) <= w <= d-bu+1,  31w <= t.

The latter upper bound uses u<=15 and log(p)>=31 log(3).
If L>=1 and S<=(L-1)w, the log-height ratio of the right
equation is <=L. Unlike the uniform L=2 and w<=1000 bounds from
stage 68, we can choose separate tighter L and w bounds for
each interval of d.

## Certified adaptive plans

For 30 intervals the script certificates69.py finds rational parameters
W,H,k,F,R,D,L and upper bounds A,Z,G for the square-root terms.
All arithmetic comparisons use Fraction and integer square-root
arithmetic. Logarithms are bounded by F^32<=2^mf and
(2Wk)^32<=2^mk, yielding log(F)<=0.694 mf/32, etc.
The general proof RationalPlan69.lean derives feasible21 using
these exact inequalities and the original determinant definition.
Blocks69.lean instantiates all 30 plans; Frontier69.lean shows a
genuine tuple cannot have any of these plans, using signedLow67 and
closeLow67, hence its membership in the remaining list.
The certificate JSON records every rational input and certified
margin. The independent enumeration of the surviving exponent
charts is in survivors69.csv.

Initial auxiliary-prime projections with common periods 12,24,36,60
did not eliminate a whole chart (sieve69.py); the new exclusions
instead come from the analytic determinant with localized height and
energy parameters. This exploratory sieve is not used in the theorem.

## Verification

Lean 4.24.0 and Mathlib v4.24.0. All four new modules built locally with
the actual stage-68 and stage-67 dependencies, including the original
stage-67 determinant. Run verify69.sh in the same project environment;
it rebuilds the preceding source files using their verification scripts
and reruns the exact plan generator before compiling the new modules.
The logs record the exact axiom reports. No main-branch change and
no external submission.
