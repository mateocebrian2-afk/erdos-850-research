# Stage 52 — reduced-period grouped certificates and a proof-carrying cache

31 December 2026. AI-assisted research directed by Mateo Cebrián Fraile. Builds on merged PR #147. Partial formal certification of the modular exclusions for the restricted descending u=5,7 family, not a solution of all Erdős #850.

## 1. Grouping by reprojection

For a projected chart (A,S) modulo M, let n|M, A'=gcd(A,n), r=n/A', beta=A/A'. Since gcd(beta,r)=1, the normalized label at n is z'≡S beta^(-1) mod r. Choose a representative S' coprime to A' with S'≡z' (mod r). The reduced chart is a necessary projection of the original: A*S'≡A'*S mod n. Therefore **exclusion at the reduced period implies exclusion at the original period**, not conversely. A residue witness at a smaller period is left unresolved, never classified as an integer solution or an exclusion.

Projection52.lean verifies the gcd reduction, the primitive representative unit scaling, and the transport of the normalized slope and determinant. The finite map validator checks valid primitive representatives, period divisibility, gcd and the projective congruence for every mapped pair.

We tried divisors of the original period with reduction factors 6,12,36,2,3. Independent exact C++ sieving found enough reduced exclusions to cover 1,142 of the 1,146 previously excluded charts; the remaining four retain their full periods (the prior independent Stage50 exclusions). Greedy weighted set cover (node count is only a cost proxy) chooses **333 distinct test charts**, with original-chart assignments:

| Period reduction factor | Original rows covered |
|---:|---:|
|12|410|
|6|688|
|3|30|
|2|14|
|1 (identity)|4|
|Total|1,146|

The chosen certificates' recorded work sum is about 1.593 billion visited search nodes, vs 6.486 billion in the original Stage50 independent projection searches, a 75% reduction in that proxy. This does not claim the same reduction in Lean execution time. Raw attempts, result statuses and the selected map are saved. Grouped52.lean verifies exact coverage of the original 1,146 rejected labels, validity of all 1,146 reprojections, and the count of 333 distinct targets. Its conditional theorem groupedPremises converts a proof of the reduced exclusions and the structural projection property into the four ProjRejects premises of Stage50.conditionalClosure. **This mapping proof does not itself establish that all 333 target charts are excluded in Lean.**

## 2. A verified optimization for the finite checker

Cache52.lean implements memoization with a proof-carrying invariant: every stored Boolean equals its mathematical evaluation. A cache miss is evaluated; a full cache merely evaluates directly. The generic memoAll and memoAny correctness proofs do not use a heuristic or external cache.

Hybrid52.lean combines cyclic tables for smaller primes (the validated Stage51 evaluator) with exact direct modular powers for larger primes. It uses the cache to avoid repeating local tests at the same prime and residue pair. The recursion returns a dependent proof that its result equals the pure mathematical Boolean tree. The implementation is arranged to avoid eagerly evaluating the proof's pure-search target at runtime. HybridSound52.lean proves completeness of the digit traversal and that a native-checked false tree rejects every compatible residue pair. There is no new mathematical axiom. Primes and generators used by the reduced plans match the Stage49 prime-order data; the field-table validation is independently checkable as well.

## 3. Multiplication by 17

The 272 affine children of the 16 non-special roots of the original 17-projection all reduce to just **34 common charts** at m=12,252,240, A=720,720: every z=0,...,16 for each u=5,7. No dependence on the old parent label is needed for these reduced tests. Common17_52.lean verifies this list and the gcd calculation for projecting a normalized B divisible by 720,720 onto 720,720·17 when 17 is coprime to B/720,720.

The exceptional parent (u,A,z)=(7,665280,7) was separately recomputed: exactly two full-period residue pairs occur. Special52.lean checks the parent enumeration and all 18 child charts with exact digit obstruction certificates (10,404 digit pairs, 612 elementary failures, 9,792 one-prime obstructions). This provides another independent formal validation of those local checks under the explicit compatibility and transport hypotheses. Four other excluded growing children remain full-period checks.

## 4. Verification status

**35 grouped targets compiled successfully** (GroupCert000–034), covering 273 original chart labels. The special 18 overlap one of those labels, giving **290 distinct original labels certified locally in Lean**, with 856 remaining. All 34 common period-17 charts passed, covering all 272 non-special affine children; together with the special 18, 290 of the 294 period-17 exclusions are now verified locally. Only four full-period growing charts remain in that projection. All eight field validation batches passed, covering 371 distinct small auxiliary primes. Lean 4.24.0 native computation uses the standard Lean compiler-trust axioms; no sorryAx was reported.

No Lean result is claimed merely because a file was generated. See the status file and the successful theorem/axiom reports, and compare Verified52.lean for the exact number of original chart labels covered by the completed reduced certificates plus the special 18. The mathematical reprojection and checker equivalence are proved independently of these execution counts. The remaining target searches are still C++ exclusions independently reproduced in Stage50.

The structural bridge from the actual descending equations, the weighted Matveev cap, and the other bulk premises of Stage50.conditionalClosure remain explicit as in prior reports. No complete formal proof of the general problem is claimed.

## 5. Reproduction

The bundled sources retain the earlier Stage51 verifier and selected Stage50 coverage definitions needed by imports. Compile Sieve51.lean, Sound51.lean, Parent51.lean, Lift51.lean, DigitCert51.lean and FullCoverage50.lean, Compose50.lean in their sibling directories (see earlier READMEs), then from stage52/:

    LEAN_PATH=../stage51 lean -o Cache52.olean Cache52.lean
    LEAN_PATH=.:../stage51 lean -o Hybrid52.olean Hybrid52.lean
    LEAN_PATH=.:../stage51 lean HybridSound52.lean
    LEAN_PATH=.:../stage51 lean FieldCert52.lean
    lean -o Projection52.olean Projection52.lean
    LEAN_PATH=.:../stage50 lean -o Grouped52.olean Grouped52.lean
    LEAN_PATH=.:../stage50 lean Common17_52.lean
    LEAN_PATH=.:../stage51 lean Special52.lean
    LEAN_PATH=.:../stage51 lean HybridSample52.lean
    for f in GroupCert*.lean; do LEAN_PATH=.:../stage51 lean "$f"; done
    LEAN_PATH=.:../stage50 lean Verified52.lean

The generated group files include pending checks; the completed status snapshot is authoritative for the result of this stage. FieldCert52.lean validates cyclic tables for the small auxiliary primes. The raw C++ runs use the independent50.cpp program from Stage50; reduce52.py generates the reduced charts, select52.py composes the grouping, and make_grouped_lean52.py generates the finite mapping certificate. The optional experiments and non-selected attempted reprojections never assert that a modular witness is excluded.

## Next goal

Complete the 333 reduced certificates; use shared parent state lists and the proof-carrying cache to accelerate the more expensive cases. A useful further route is to exploit already-forced prime factors to choose richer common periods, rather than enumerate all original child labels anew. The four exceptional full-period candidates remain explicit. This work advances formal certification of the conditional branch proof, not other cases of #850.
