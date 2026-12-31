# Stage 48 — Closing the fixed-a tails through a=47

31 December 2026. AI-assisted research directed by Mateo Cebrián Fraile. Continues Stage 47 (PR #144). Conditional on the earlier descending reductions and sieve coverage; not a solution to Erdős #850.

## Summary

In the descending u∈{5,7} families, the earlier restriction a≥37 is improved to:

- **a≥53**;
- **2^51 = 2,251,799,813,685,248 divides t−u**;
- with the previously proved range 0<t−u<t<2p, **p>2^50 = 1,125,899,906,842,624**.

These implications follow from the numerical exclusion of a∈{37,41,43,47}, the earlier exclusions, 5040|B, gcd(a,B)=1, and dyadic divisibility. High53.lean proves the finite candidate list and both inequalities/divisibility from the explicit hypotheses. This does not exclude arbitrary a≥53.

## Fixed-a case coverage

Use the stage-47 fixed-a prefix output and, for each surviving parent, the forced affine restriction for multiplier k=a (a prime dividing a, so k∤B). All affine children have been checked, including the newly completed a=47 search. The weaker necessary congruences used in the numeric checks are retained.

| a | affine children | initially excluded | modular witness charts | subsequent child rows | terminal witnesses |
|---:|---:|---:|---:|---:|---:|
|37|296|292|4|92|0|
|41|656|643|13|234|0|
|43|688|687|1|18|0|
|47|752|749|3|54|0|
|Total|2,392|2,371|21|398|0|

The entire 21-chart witness frontier was processed. For each chart we recomputed complete parent residue sets, using exactly the stage-47 lifting transport, and enumerated the 18 children from multiplier 17. One intermediate witness for a=37 was refined into 20 children using 19. All 397 terminal children were excluded; no terminal LIMIT, INVALID or CAP was used. The C++ repeat run with full residue pair export reproduced the first run byte-for-byte. The previously reported 18 witnesses for a=37,41,43 all disappeared; the three extra witnesses for a=47 also disappeared.

## Independent arithmetic checks and Lean

1. audit48.py verifies exact child-chart coverage, no skipped witness chart, and closure of every finite tree. Its input is the original stage-47 frontier, fixed-a tables and affine output, plus the 21 witness-root searches and their refinements.
2. direct48.py independently recomputes all 398 subsequent lifts by direct modular exponentiation in the orbit X ∈ 2^a·(F_l^*)^A. It agrees exactly with every child residue list, using uncompressed enumeration (no Stage 47 log lookup or bit masks). The equality of this orbit restriction to the earlier log predicate uses J+Sa=0 mod A and gcd(A,S)=1.
3. LocalBatch00.lean through LocalBatch13.lean prove 14 finite native_decide checks covering all 398 local lifts. They enumerate every digit pair, validate the transport unit and congruence, and compare the resulting list with the recorded child pair set. The generator script make_lean48.py generates the full input, combined equivalent source Local48.lean, the split modules and the order certificate PrimeCheck48.lean.
4. PrimeCheck48.lean verifies primality and generator order criteria for all 213 auxiliary prime/generator pairs.
5. Coverage48.lean verifies prefix-case coverage (relative to the stage-46 projected frontier), affine and descendant coverage, every witness being refined, and strict period growth. High53.lean proves the three arithmetic implications described above.

All 23 theorem reports (14 local batches, 1 generator check, 5 coverage checks, 3 arithmetic lemmas) compiled in Lean 4.24.0, Std only, with no sorry or new mathematical axioms. The finite computations use native_decide (Lean.ofReduceBool and Lean.trustCompiler). This certifies the 398 final lifts **conditional on the supplied complete parent residue lists**. Earlier exhaustive parent-state collection, the prefix and initial 2,392 affine exclusions are still C++ computations. The cap B<10^12 and earlier stages' coverage remain inherited hypotheses. The result is a partial conditional restriction, not a fully kernel-certified closure of the branches.

## Reproduction

The ZIP keeps stage45/, stage47/, stage48/ as siblings; stage47/ provides the required original frontier, prefix tables, initial affine results through a=47 and source. Run from stage48/:

    g++ -O3 -std=c++17 tail48.cpp -o tail48
    g++ -O3 -std=c++17 tail48_pairs.cpp -o tail48_pairs
    for i in 0 1 2 3 4 5; do
      ./tail48 < task$i.txt > tail_$i.csv 2> tail_$i.log
      ./tail48_pairs < task$i.txt > pairs_$i.csv 2> pairs_$i.log
    done
    python3 audit48.py
    python3 direct48.py
    python3 make_lean48.py
    python3 make_coverage48.py
    lean High53.lean
    lean PrimeCheck48.lean
    lean Coverage48.lean
    for f in LocalBatch*.lean; do lean "$f"; done

Python direct check and generator require SymPy. Local48.lean is the combined source; the split modules are the compiled version. The original modular search implementation and exact raw CSVs are included to allow independent scrutiny. No new external mathematical theorem is asserted.

## Next goal

The new lower bound on p and the uniform dyadic residue of E/2^(a−2) are more valuable than merely continuing to eliminate successive small a. The general target remains the finite projected B,D frontier: seek a strategy applying uniformly to all remaining a, exploiting E≡0 mod 2^51 together with the normalized p- and q-adic divisibilities. Alternatively, fixed a=53,59,61 are concrete diagnostic tests, not a route to a general proof by themselves.
