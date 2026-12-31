# Stage 53 — exact partition of the 17-projection, verified search optimizations

31 December 2026. AI-assisted research directed by Mateo Cebrián Fraile. Extends merged PR #148. Work concerns the descending u=5,7 family under the arithmetic and structural hypotheses of Stages 49–52; not the general Erdős #850 problem.

## 1. Period-17 partition

Cover17_53.lean proves in Lean that the 294 excluded labels in the original period-17 projection comprise a disjoint union of 272 affine labels (reduce to the 34 shared charts already checked in Stage 52), 18 special-parent labels (previously checked), and exactly four growing charts:

* (u,M,A,z) = (5,147026880,24504480,1), (5,147026880,24504480,5)
* (u,M,A,z) = (7,147026880,24504480,1), (7,147026880,24504480,5)

The representative S is respectively 1 or 23. The theorem projection17Rejects supplies the entire period-17 rejection-table premise from the compatible reprojection property and these three explicit sets of exclusions. It is not a claim that the structural compatibility bridge has been discharged. The partition is independently checked by native_decide.

## 2. New sound optimizations

* Lazy53.lean: compute residue keys only for prime tests reached by Boolean short circuiting, rather than eagerly forming every key in the level. Proof: lazyWalkCorrect and excludedLazyEq.
* Dense53.lean: optional, exact precomputed two-dimensional residue tables for small prime periods. The correctness theorem denseRowsSound proves that an in-bounds lookup equals the original evaluator, and missing entries fall back to evaluation. excludedDenseEq and excludedDenseSound establish preservation and soundness.
* Fast53.lean: precompute the four level gcds for Ereq=64. qDormant and activeQEq prove that if the necessary gcd condition holds, any q-test whose prime divides A, or whose period is not active, may be omitted. This is a mathematical simplification of the local test, not a heuristic approximation. Theorem excludedFastEq preserves the original exact Boolean tree.
* Pure53.lean: optional hash-free traversal, using dense lookup and lazy direct tests, with pureWalkEq and excludedPureEq. This is an alternative implementation, not a claim that it necessarily runs faster for every chart.

All four modules compile with no sorryAx. The soundness statements retain the original local compatibility hypothesis. Native computations use the standard Lean compiler-trust axioms.

## 2a. A scalable verified execution workflow

The decisive engineering improvement is that the Linux Lean 4.24.0 compiler emits C from the very same verified source modules. We use `lean -c`, then `leanc -DLEAN_EXPORTING -O3 -fPIC -shared` to build a module named Pure53.so, and load it with `lean --plugin=.../Pure53.so`. The plugin initializes the exact compiled source module; no handwritten C or C++ result is accepted as a proof. The actual theorem statements still use `by native_decide`, and can be re-run without the plugin (more slowly). The benchmark on Stage52 group 000 completed with the dense verifier without the plugin in 160.237 s wall time, and with the compiled fast verifier in 4.905 s wall time (approximately 32.7x in this measured environment). This compares two verified implementations, not a controlled isolated compiler-only speedup. The hash-free alternative took 309.579 s without the plugin and is not the selected bulk method.

All four original full-period growing charts (rather than a reduced-period heuristic) successfully recompiled with the fast native verifier in 25, 53, 45, and 68 seconds wall time respectively while other jobs ran. Each `NativeGrow*.lean` checks the exact full-period plan. The 34 common charts and 18 special lifts were rechecked as well. Certified17_53.lean combines the real 38 grouped/growing local check theorems and the 18 special lift check theorems, including the parent enumeration, into period17FromCertificates. Its assumptions are explicit reprojection and arithmetic-to-local compatibility, not the unproved table itself.

Scope53.lean proves a reusable theorem transferring verified concrete local checks through the Stage52 map to any covered set of original charts. Certified23_53.lean and Certified19_53.lean instantiate it with 71 and 80 distinct verified target checks, discharging their full numerical rejection tables under the same structural compatibility bridges. Certified29_53.lean is the analogous generated certificate. Its verification status is listed below, rather than inferred from its presence.

## 3. Alternative reductions investigated

The exact C++ program independent50 was run on unique reduced period-19/23/29 charts produced by extra divisors 18, 24 and 72 (142 each; every one had a modular witness). The selected factor-8 exploration was interrupted; its LIMIT rows do not certify exclusions. These are modular witnesses, not integer solutions. Reduced period selection therefore remains based on the successful Stage52 map.

Different factor orders for the first growing period-17 chart were compared. Moving 17 ahead of 13 or 11 raised the number of visited nodes substantially. The first chart was also excluded using a subset that retains all nontrivial orbit tests (N>1) and only the N=1 tests with l≤100; the search used 13,280,213 nodes versus 12,781,725 for the original full test list. This is a computational test, not by itself a Lean certificate.

A stronger dyadic filter E divisible by 512 (as derived in the Stage50 proof dependency register for A divisible by 210) was explored at alternative A*4 and A*8 periods. All four A*4 charts had modular witnesses; the A*8 search was interrupted and is not an exclusion. The original Stage52 route is unchanged.

## 4. Completed checks

**All 333 grouped target checks passed in Lean; every one of the 1,146 original main projection exclusions is now covered.** Verified53.lean proves the exact set equality `all1146`, with 294 (17), 228 (19), 276 (23), and 348 (29) labels, no remaining uncovered labels. PlanAudit53.lean checks all 333 input chart labels, primitive representatives, inverses, period products and the divisibility/activation of every listed prime test. The small-prime field tables were verified in Stage52.

The period-29 aggregate passed after changing its data representation to keep compact Specs instead of eagerly materialized RawPlans; the first large aggregate was killed for memory, not a failed numerical exclusion. Scope29_53 and the five Certified29Part files are the checked replacement. All four `period...FromCertificates` theorems have compiled. MainClosure53.lean proves `mainProjectionPremises53` and `conditionalClosure53`, replacing the four main table premises by explicit structural/local compatibility bridges.

**An additional 18,912 initial exclusions were verified, completing all 24,112 initial rejected charts** (61 batches: 60 of 400 and one of 112). All 13 batches previously verified in Stage51 were freshly rechecked, and all 48 formerly pending batches passed. RootCoverage53 proves the new labels are distinct from the previous 5,200 and lie within the initial rejected set. Initial53.lean proves that the 24,112 distinct checked labels cover the initial rejection table and derives `initialRejectsFromChecks53` from explicit local compatibility. InitialClosure53.lean integrates this theorem with the complete main projection certificate; no numerical claim about the still-unverified ×11 or ×13 bulk tables is made.

These calculations and composition theorems use Lean's standard native compiler-trust axioms; no sorryAx or additional mathematical axiom appears in the successful reports.

Completed local numerical checks are distinguished from generated or interrupted jobs. The exact original-label coverage is computed from the Stage52 map and verified separately in Lean. No full solution or unconditional closing theorem is claimed.

## 5. Remaining proof obligations, even if all principal projections pass

The Stage50 early bulk tables contain 24,112, 42,037 and 5,500 rejected labels for the initial, ×11 and ×13 refinements respectively. Prior Stage51 certified 5,200 distinct initial labels and all 234 extra-parent lifted labels. Stage53 has now checked the complete initial table, including the 18,912 formerly pending exclusions. Thus formal verification of the 42,037 and 5,500 remaining refinement exclusions, the explicit arithmetic-to-compatibility and reprojection bridges (including initial/refinement coverage), and the real analytic Matveev cap are still required for the restricted descending family. The complete general Erdős #850 also contains other cases. Do not equate complete local projection tables with a solution of all #850.

Reproduction: from stage53 use Lean 4.24.0/leanc, run build_native53.sh, then reproduce53.sh. The ZIP includes the sibling definitions and source inputs. Native group files include generated pending jobs; only the zero exit-code snapshot and corresponding theorem axiom logs are certified. The aggregate theorem statements can also be checked without dynamic compilation, at higher computation cost.
