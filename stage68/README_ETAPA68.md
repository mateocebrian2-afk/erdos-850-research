# Stage 68 / Etapa 68 — inverse low-height sector reduced to two b values

2027-01-01. Successor to stage 67 (PR #163).

## Main result (formal, not a heuristic)

For the inherited inverse orientation, suppose

* p,q are primes, p > 970000000000000, q >= 11;
* b>0, 6|b, c<a, 3<=u<=15 odd, 2u<t, (u+2)b<d;
* gcd(c,d)=1, d odd and 3 does not divide d;
* 2^a<=p; 2^a p^b+1=3q and 2^c p^d+1=3^t q^u;
* the inherited ternary dichotomy 3^t<p^1000 OR 3^(33t)<q^u.

Then **b is 6 or 12**, and

    b^2+bu <= d < 195+u(b+1).

In addition, b=6 forces p < (2^a)^7, while b=12 forces p < (2^a)^2.

The theorem is Stage68.heightRestriction68 in HeightBudget68.lean;
its predecessor Stage68.finiteLowHeight68 and the exclusion
Stage68.closeLargeB68 have only the standard axioms
[propext, Classical.choice, Quot.sound]. No sorry, no native_decide
in these analytic conclusions. They do not require a separate gcd(b,d)
assumption, the stage-62 degree cap, or the q-side tail. The inherited
large-p bound is an explicit hypothesis, based on the published
Dorais–Klyve computation as identified in stage 65, not a new independent
search. The ternary dichotomy is the explicit stage-62 hypothesis; this
stage uses the actual stage-67 ternary determinant source for the new
closure. This is a restricted Family850 result, **not a solution of
the original Erdős problem**.

## Complementary mechanisms

1. Negative binomial truncation at even depth k:
   (1+X)^(-u) = sum_{j<k} (-1)^j choose(u+j-1,j) X^j modulo P^k,
   where P=p^b and X=2^a P. Exact polynomial witnesses for u=3,5,...,15
   at k=40, with all shorter truncations following by divisibility.
   All doubled coefficients for 0<=j<40 fit below the inherited p
   threshold (kernel-checked finite inequality). With 2^a<=p and
   k<=b, the alternating sum is strictly negative and its absolute
   value is <P^k/2. The shifted equation therefore implies
   P^k<2*3^(t-u). Independently c<a gives 3^(t-u)<p^(d-bu).
   Choose k=min(b,2*floor(d/(2b))). For b>=18, the large ternary
   alternative is excluded and the small alternative gives
   d<1000+u(b+1); k<=40 follows. If d<b^2+bu, the two bounds contradict.

2. When d>=b^2+bu with b>=18, put w=t log(3)/log(p), S=u(b+1).
   The equation implies d<w+S, hence w>b^2-u>=309 and S<w.
   Also w<=1000, t>=31w and the log-height ratio is at most 2.
   The original ternary determinant with the stage-67 positivity
   generalization now works with the plan W=16,H=18,r=16,R=16.16,
   D=1,k=F=500, K=floor(t/16). This closes every b>=18.

3. For b=6,12 the same p-tail excludes d<b^2+bu. The large ternary
   alternative would then contradict 33d<34u(b+1); hence w<1000.
   If d>=195+u(b+1), w>=195 and S<=195, so again L=2.
   For 195<=w<=309 a new smaller energy plan has W=H=r=13,
   R=13.03,D=1.03,k=460,F=160,K=floor(t/13). The two upper
   contributions are at most 37.34 and 39.4, strictly below 78.
   For 309<=w<=1000 use the previous plan. Therefore d<195+S.

4. Generalized digit budget: if U^m<=p and k<=m(b-1)+1 then
   U^j<=p^(b-1) for every j<k, so the no-carry proof still works.
   Use even depth min(36,2 floor(d/12)) for b=6,m=7 and
   min(22,2 floor(d/24)) for b=12,m=2. The freshly proved
   upper bound for d supplies the contradiction in both cases.

## Finite frontier

The surviving (b,u,d) tuples after the proved inequalities and
gcd(d,6)=1 are 392 for b=6 and 140 for b=12: **532 total**.
For b=6,12 the gcd(b,d)=1 condition is automatic.
With the additional published Bennett-based gcd(d,u)=1 condition
(stage 61), **482 remain** (355 and 127). These are candidate exponent
charts, not solutions, and not a finite search over p or a.
Frontier68.lean proves list membership from the stated restrictions.
Only the four cardinality equalities use native_decide, with the
compiler trust explicitly printed. frontier68.py independently
enumerates the exact same filtering rule in integers; frontier68.csv
lists all 532 charts and the extra Bennett flag. No exclusion beyond
these constraints is asserted.

## Verification

Lean 4.24.0, Mathlib v4.24.0. All eight stage-68 modules compiled
locally against genuine stage-67 core objects (23 unchanged original
archive dependencies and the two generalized stage-67 modules).
The exact compiler logs are included. Run verify68.sh in a matching
Lean environment, passing the unpacked original stage29 source directory.
This first rebuilds stage67, then all eight modules. No main-branch
change or external submission.
