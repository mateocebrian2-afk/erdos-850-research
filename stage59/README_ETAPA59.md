# Stage 59 — independent projected sieve for descending u=3 and u=9

## Scope and previous status
Stages 35–36 reduced the investigated descending Family850 to u in {3,5,7,9}. Stage 37 gave a classical cubic Padé argument for all multiples of 3; its Lean exclusion still has an explicit PadeCertificate hypothesis. We do not assume that certificate here. This is a new independent modular route, not a claim that the full original Erdős 850 problem has been solved. The Stage57 genuine full-source rebuild for u=5,7 remains separate.

Use the same normalized charts A=gcd(B,M), (A,S) primitive, z=S mod (M/A), B=b/gcd(b,d), E=t-u, and exact local relation y=3^E(x+1)^u-1, y^A=2^J x^S. The arithmetic consequences are as in stages 45–56: p>10^8, q>p, a>=5 odd, b divisible by 6, c>=a+3, primitive exponent pairs, gcd(E,u)=1, 2^(a-2)|E, determinant and 2(bc-ad)|q-1, etc. Stage58 supplies the same 420e9 bound if needed later. No upper bound was needed to classify these two initial periods.

## Results
The root period is 60,480, and the next period is 665,280. The 13,824 valid normalized labels for each u are enumerated exactly; this count is independently proved by Lean.

| u | root labels | root excluded | root witnesses | refined children | first excluded | first witness | first limit | retry excluded | final witness | final limit |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|3|13824|12171|1653|19836|18768|167|901|725|181|162|
|9|13824|10756|3068|36816|35118|779|919|739|800|159|
|Total|27648|22927|4721|56652|53886|946|1820|1464|981|321|

Every root and every affine/growing child of every surviving root was processed. Every one of the 2,766 open children was retried with a larger node budget (1,000,000) and more stringent necessary dyadic and determinant filters. No LIMIT has been counted as EXCLUDED. The frontier is now 1,302 labels: 343 for u=3 and 959 for u=9. This represents 621 distinct original root labels (157 and 464, respectively). In the u=3 frontier, all remaining child A are multiples of 12 and at least 336, hence **12|B** conditional on full correctness of the exclusions. No analogous improvement beyond 6|B has yet been obtained for u=9. These are modular labels, not integer solutions.

The independent direct subgroup-power checker reproduced the validity of all 4,721 root witnesses, 946 first refinement witnesses, and 981 retry witnesses (6,648 witness records across the three computations, not necessarily different pairs). It also checked exact label coverage, no skipped root or child, and prime/generator criteria. The initial weak-filter comparison (without binary or determinant filters) excludes 10,645 u=3 roots with one limit, but has a modular witness at every u=9 root; the stronger arithmetic filters are essential in both branches.

## Lean
* Binary59 specializes the four exact finite normalized binary congruences to u=3 or 9. Good59 proves the generic arithmetic acceptance step, including coprimality, dyadic residue and the determinant representative.
* Bridge59 derives the necessary filter from the actual equations and stated structural hypotheses; the dyadic requirement req54(A) is provided by the previous proved lemma. The stronger q-filter has the same algebraic form proved in QFilter55; it is valid precisely when l and l-1 divide the current period and l divides J.
* Initial59 and Quick59 independently compile the original Stage51 finite checker for 218 DISTINCT excluded root labels (112 for u=3 and 106 for u=9); the 234 total listed checks include 16 duplicates. They also verify the exact root label count. These checks use native_decide, with the recorded Lean.ofReduceBool / Lean.trustCompiler axioms. No sorryAx or custom axiom appears.
* The remaining bulk exclusions are exact C++ computations, not yet individually checked by Lean. The full arithmetic and coverage connection for these two branches is not yet a full Lean theorem. The 1,302 frontier labels are open, not claimed solutions.

## Reproduce
Code: sieve59.cpp (adapted Stage45 search, exponents 3 and 9), retry59.cpp (stronger constraints and larger budget), reproduce59.py, audit59.py, audit_retry59.py. The four ZIPs contain all raw tables, original task order, and frontier. Unzip alongside the scripts to audit existing results instead of repeating the search. Run python reproduce59.py to execute the entire deterministic computation and audit it. Run python audit59.py and python audit_retry59.py to audit saved tables using SymPy solely for independent prime/root checks and exact Python modular exponentiation.

Lean 4.24.0, Std only: compile previous stage50/Logic50, stage51/Sieve51, stage55/Arithmetic55, Binary55 and Good55, stage54/Dyadic54 in dependency order, then Binary59, Good59, Bridge59, Initial59 and Quick59 with those directories on LEAN_PATH. Fresh axiom reports are included.

Next: process the 321 LIMIT nodes without losing complete parent coverage (transport parent states rather than enumerate all residues anew), then refine the 981 witness charts by 13 and further adaptive prime projections, retaining the Stage58 cap for forced growing slopes.
