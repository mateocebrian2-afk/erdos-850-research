# Stage 54 — all finite rejection tables and normalized projective structure

31 December 2026. AI-assisted research directed by Mateo Cebrián Fraile. Extends merged PR #149 (Stage 53). This is a conditional theorem for the restricted descending family with u=5 or 7, not a resolution of the general Erdős #850.

## 1. Complete local numerical certification

| Table | Original excluded labels |
|---|---:|
| initial | 24,112 |
| refinement ×11 | 42,037 |
| refinement ×13 | 5,500 |
| extra lifted charts | 234 |
| principal projection ×17 | 294 |
| principal projection ×19 | 228 |
| principal projection ×23 | 276 |
| principal projection ×29 | 348 |
| **Total** | **73,029** |

Stage 53 checked the initial and the four principal projection tables. Stage 54 completes the two refinement tables and recompiles the 13 extra-parent and 13 digit certificates, deriving a single theorem for the 234 extra lifted labels from their exact parent state sets and digit obstructions.

For ×11, 40,437 original labels were independently checked in 102 direct Stage51 batches. The last four heavy batches were replaced by a formally verified alternative: 1,600 original labels map to 1,210 tested targets (425 identity/full-period targets and 785 strict reduced-period targets). The 86 alternative batches all passed Lean. The four obsolete direct searches were interrupted after their full alternative coverage was established; they are not counted as completed direct checks.

For ×13, 446 original labels were independently checked in 15 direct batches. The remaining 5,054 labels map to 1,441 checked targets: 24 full-period targets and 1,417 strictly reduced-period targets, all checked in 115 batches. Independent C++ trials were used only to discover candidate reprojections, never as trusted certificates. Every selected target was recomputed in Lean using exact modular arithmetic. Exact original-label set cardinality, coverage, inclusion in the expected exclusions, and validity of every reprojection are Lean theorems. All auxiliary prime/generator pairs in the checked plans match the independently verified Stage49 registry. Small-prime tables for the 149-prime base period were rechecked as appropriate (129 small-prime tables).

The local numerical checks use the standard Lean compiler-trust axioms of native_decide, with the verified Stage53 native plugin compiled from unchanged Lean sources. There is no additional mathematical axiom and no sorryAx in any reported successful theorem.

## 2. New arithmetic simplification

Dyadic54.lean proves reqDiv54 from the previously derived arithmetic hypotheses: a≥5 odd, gcd(a,B)=1, A|B and 2^(a−2)|E. If 5|A then a≥7 and 32|E; if also 7|A then a≥9 and 64|E. Otherwise 8|E. This makes stronger local necessary tests available without assuming a fixed a or claiming that a necessary condition is sufficient.

ReducedCore54.lean proves checkAnySound54: an exclusion found by either the original Ereq=8 checker or an optional stronger necessary divisibility checker rejects a pair compatible with both. Reprojections of the original labels obey the Stage52 exact validProjection condition. Combined11_54 and Combined13_54 assemble the actual checked batches and maps into complete rejection-table theorems.

## 3. Corrected refinement bridge and normalized arithmetic

The previous Refines premise in Stage50 quantified over every multiplier, including k=0 and composite multipliers; that was too strong for interpreting the charts of a genuine integer solution. FreshChain54.lean replaces it with precisely the seven calls made by the proof (×11, ×13, the two ×17 calls, ×19, ×23, ×29), verifies the relevant primes are fresh, and proves the finite chain under only those refinements.

Normalization54.lean constructs Bézout coefficients by Euclidean recursion, constructs a normalized bounded label when the quotient is coprime to the cofactor, proves uniqueness by modular cancellation, and defines
  Normalized54 B D U (u,M,A,z)
by u=U, M>0, A=gcd(B,M), z<M/A, and ((B/A)z) mod (M/A)=D mod (M/A).

It proves:
- normalizedExists54, normalizedDiv54: the label exists at each positive period, and A divides B.
- normalizedRefine54 and normalizedUsed54: the affine or growing child is forced for the scheduled prime multiplications.
- normalizedPrimitive54 and normalizedInitial54: with 6|B, gcd(B,D)=1 and U in {5,7}, the normalized initial label lies in the actual initial table.
- normalizedRepRel54 and normalizedProjection54: the normalized relation transports across each checked validProjection, using the earlier unit-scaling determinant identity.

All these theorems compile without sorryAx; the normalized arithmetic results do not depend on unproved finite claims except the finite fresh-period schedule.

## 4. One conditional closure without any numerical exclusion-table premise

AllTables54.conditionalClosureAll54 integrates all eight checked rejection tables with the corrected finite chain. NormalizedClosure54.normalizedClosureAll54 then discharges initialization, projected-divisor, refinement and reprojection assumptions for actual normalized B,D. Its remaining premises are: B positive, 6|B, coprime B,D, U=5 or 7, the analytic cap B<420000000000 and the chart-wise local arithmetic compatibility consequences of the original descending solution (including the special parent transport and digit compatibility). A theorem from the actual equations to those compatibility consequences and the analytic cap still needs to be completed and independently verified. Other branches of the original #850 are outside this family. The 73,029 figure counts original rejected labels in the eight discrete tables, not a percentage of the overall open problem.

## 5. Reproduction

The Stage54 ZIP includes the Stage53 source bundle plus new source, status snapshots, independent exploration inputs/results, maps, Lean proof logs and reproduction scripts. Build the unchanged native plugin with the official Lean 4.24.0 compiler and leanc using Stage53/build_native53.sh. Reproduce the prior stages via stage53/reproduce53.sh when their compiled modules are absent, then run stage54/reproduce54.sh. No native binary or handwritten C++ exclusion status is required as a trusted Lean proof. Only zero status code rows and the exact aggregate checked theorems are included in coverage.

The next goal is to prove the local arithmetic compatibility implications directly from the descending equations and to discharge the real analytic cap, not to repeat the fully certified eight finite tables.
