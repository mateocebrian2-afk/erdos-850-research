# Stage 51 — verified digit certificates and a general Lean sieve

31 December 2026. Research directed by Mateo Cebrián Fraile, AI-assisted. Builds on merged PR #146. This is progress toward a complete formal certificate of the restricted descending u=5,7 branches; it is not a solution to all Erdős #850.

## What has been certified in this stage

1. **5,200 distinct initial excluded charts** out of 24,112 exclusions in Stage50 (13 batches of 400). The Lean evaluator recomputes each chart rather than reading a claimed status. RootCoverage51 checks these 5,200 labels are distinct and among the initial rejected charts of Stage50. The 100-chart pilot also compiled, but is not added to the distinct count. Remaining initial exclusions: 18,912. No completion is claimed for the other generated root/round batches.
2. **All 13 extra parent charts:** Lean independently enumerated their full small-prime residue lists and filtered them against the additional primes, obtaining exactly the supplied 94 complete full-period pairs. The 13 ParentCert*.lean theorems check equality of the pair sets, not just witness validity. Together with collectComplete and parentComplete, this proves every compatible parent pair is recorded.
3. **All 234 extra lifted charts:** 13 sets of 18, exactly Stage50.extras17. Instead of trusting the C++ claim "EXCLUDED", the C++ certificate generator records one failed local prime (or an elementary condition failure) for every digit pair. Lean checks the supplied index against the actual direct modular arithmetic predicate. There are exactly 488,988 digit pairs in these lifts, 24,412 failing elementary filters and 464,576 with a checked one-prime obstruction. All 13 DigitProof*.lean theorems compiled. Six further LiftCert batches (108 charts) were also recomputed directly without the supplied obstruction indexes; these overlap the 234 and are not added as new exclusions.

The new certificates use only p>10^8 and E≡0 mod 64, as Stage50. The full parent period is m=8,648,640, with 149 admissible prime tests (129 small-prime tests plus 20 large direct tests). The lift by 17 adds 127 primes. The generator pairs match the Stage49 prime-order certificates exactly. The small logarithm tables are constructed by Lean itself, with recurrence, inverse, plus/minus and full nonzero-residue coverage checked natively. No C++ arrays are trusted by the Lean verifier.

## General soundness and composition

Sieve51.lean defines the executable finite checker. Sound51 proves completeness of each digit enumeration, of the cyclic-class index traversal, and that a compatible exponent pair necessarily reaches a true leaf: exclusionSound is the corresponding refutation theorem. Parent51 proves completeness of the full parent-pair collector. Lift51 and DigitCert51 prove every compatible lift must be detected; digitCertSound checks the exact rejected candidate and the provided prime index. An invalid or out-of-range certificate index cannot certify a compatible pair.

OrbitSound51 verifies exact cyclic-table recurrence and inverse properties, Inverse51 proves cancellation in the local log congruence, LocalBridge51 proves an index satisfying that congruence lies in the class tested by localOK, and PowSound51 proves square-and-multiply computes the exact Nat modular power. Bridge51.certifiedNoLift is the formal contradiction from the checked parent set, the verified digit certificate and the explicit transport/compatibility hypotheses. BundleCoverage51 checks that the 13 parent charts and 234 child charts are precisely the extra charts in Stage50. These lemmas provide a general verified route to reusing the checker in subsequent projections.

There are **78 recorded successful theorem/axiom reports**, including all 13 parent and all 13 digit certificate reports, 13 completed root batches and six redundant direct lift batches. No sorry or new mathematical axiom appears in the successful results. Native finite checks rely on Lean.ofReduceBool and Lean.trustCompiler. These are proofs of exact **finite computation**, relative to the explicit modular compatibility predicates. The remaining work is to instantiate the structural compatibility and transport for an actual descending solution in the Mathlib proof, and fill the remaining bulk rejection premises of FinalChain50.conditionalClosure. We have not claimed a full kernel-checked proof of the larger result.

## Files and reproduction

Stage51/ contains the complete 13-parent data and 234 compact certificates, verified outputs, root batches and pending generated root/round batches. Stage50/FullCoverage50.lean and Stage49/PrimeCheck49.lean are bundled for the coverage and prime reference. Generated data are already included; regeneration scripts use the raw Stage49/50 reference CSVs available in the prior ZIPs.

With Lean 4.24.0:

    lean -o Sieve51.olean Sieve51.lean
    LEAN_PATH=. lean -o Plans51.olean Plans51.lean
    LEAN_PATH=. lean -o Sound51.olean Sound51.lean
    LEAN_PATH=. lean -o Parent51.olean Parent51.lean
    LEAN_PATH=. lean -o Lift51.olean Lift51.lean
    LEAN_PATH=. lean -o DigitCert51.olean DigitCert51.lean
    LEAN_PATH=. lean -o ParentData51.olean ParentData51.lean
    LEAN_PATH=. lean ParentFieldsCert51.lean
    for f in ParentCert*.lean DigitProof*.lean; do LEAN_PATH=. lean "$f"; done
    # These are the batches actually verified in this stage:
    for i in 00 01 02 03 06 07 08 09 10 11 12 13 15; do LEAN_PATH=. lean Root$i.lean; done
    LEAN_PATH=. lean -o Inverse51.olean Inverse51.lean
    LEAN_PATH=. lean -o OrbitSound51.olean OrbitSound51.lean
    LEAN_PATH=. lean LocalBridge51.lean
    LEAN_PATH=. lean PowSound51.lean
    LEAN_PATH=. lean Bridge51.lean
    cd ../stage50 && lean -o FullCoverage50.olean FullCoverage50.lean && cd ../stage51
    LEAN_PATH=.:../stage50 lean BundleCoverage51.lean
    LEAN_PATH=.:../stage50 lean RootCoverage51.lean

The raw C++ parent collector and certificate generator are included as reproducible inputs, not trusted proofs: collectFull51.cpp and gencert51.cpp include no external source dependency. Their inputs and outputs are bundled. Pending root and first-refinement batches are generated, not verified; consult root_status51.txt and the successful logs, rather than assuming compilation from the presence of a Lean file.

## Next goal

Apply the verified digit-certificate method to the 1,146 main projection exclusions. The saturated parent charts may have enormous live residue sets, so a scalable certificate should split by smaller periods or provide a compact tree of local obstructions rather than explicitly list every residue pair. Continue the remaining root/round batches in parallel. The 234 extra-chart exclusions have now been certified relative to the explicit compatibility and transport conditions, with parent completeness certificates and exact chart coverage.
