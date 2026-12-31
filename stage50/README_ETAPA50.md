# Stage 50 — independent reconstruction of the descending computational proof

31 December 2026. AI-assisted research directed by Mateo Cebrián Fraile. Builds on merged PR #145. This is a closure of the **restricted descending quintic/septic family conditional on the structural and analytic inputs and the exact modular computations**. It is not a solution of all [Erdős #850](https://www.erdosproblems.com/850).

## Result

The Stage 49 closure has been reproduced with a self-contained implementation that does not import the Stage45 or Stage49 algorithms. It uses direct finite-field power tables (not discrete-log lookup), reverse lexicographic digit traversal and its own factor-order search. All auxiliary primes are strictly below 100,000,000; all final projections need only E=t−u divisible by 64. Consequently the exclusions of fixed a in Stages 46–48 and the enormous lower bound p>2^50 are not needed.

We regenerated the complete path, rather than assuming the old 16-root or 105-chart frontier. The observed outputs are:

| Step | Exact input charts | Excluded | Retained |
|---|---:|---:|---:|
| Initial m=60,480, both u=5,7 | 27,648 | 24,112 | 3,536 |
| Refine by 11 | 42,432 | 42,037 | 395 |
| Refine by 13 | 5,530 | 5,500 | 30 |
| Refine the 13 extra classes by 17 | 234 | 234 | 0 |

All 30 survivors of the third step have A divisible by 210, and all 17 remaining classes are exactly the Stage49 initial frontier. The first 27,648 results have precisely the same survivor set as Stage45; the first refinement is stronger (395 rather than 543 survivors). We also recomputed all 2,688 descendants of the old 16 roots as a redundant cross-check, obtaining the same 17 survivors, but this old frontier is no longer a premise of the new route.

The 1,146 previously excluded children of the four independent prime projections (17,19,23,29) were **all reproduced** with the independent code under the weaker p>10^8 and E≡0 mod 64 assumptions. No LIMIT occurred in any of these runs. The 48 previously retained growing children need not be solutions; all are retained only as possible charts. The logical coverage makes every surviving root force A·17·19·23·29 | B. The contradiction remains

    B ≥ 465,817,912,560  and  B < 420,000,000,000.

The latter follows from the sharper rational application of [Matveev's original weighted Theorem 2.1](https://doi.org/10.1070/IM2000v064n06ABEH000314) in Stage49 (TIGHT_CAP49.md). See STATUS_HYPOTHESES50.md for the exact dependency chain.

There were **76,990 independent search cases** on the new proof path (including the rechecked exclusion rows), plus 2,688 redundant descendant checks, for 79,678 total. The complete CSVs are bundled. These are counts of modular chart searches, not candidate integer solutions.

## Lean verification

The following new standalone Lean 4.24.0 modules compiled without sorry or added mathematical axioms:

* Logic50.lean: weakening to 210|B, 64|E (in fact 512|E); label transport, digit coverage, exact power-period reduction, local identity and determinant transfer.
* BitsAudit50.lean: exact small-a binary table and periodicity checks, plus uniform binary divisibility.
* Coverage50.lean: independent old-root descendant and 1,146 exclusion-row coverage (redundant comparison).
* FullCoverage50.lean: compact finite data of the **entire new route**. The generated flags are aligned to the mathematically generated chart order and the actual CSV keys are checked by Python. Lean independently checks the sizes, partitions, growing-child conditions and final root values.
* Compose50.lean: general logical composition of row exclusion, refinement and divisibility. No modular search algorithm is assumed in these abstract lemmas.
* FinalChain50.lean: theorem conditionalClosure combines all new coverage and the final contradiction. Its premises are the initial chart, the exact refinement and divisor properties, the analytic cap, and eight Rejects/ProjRejects hypotheses asserting the correctness of the indicated finite exclusion tables. It does NOT assume the old 16-root or 105-chart frontier.

The 39 recorded theorem reports plus 10 finite length/partition helpers in FinalChain50 compile with the standard logical axioms and, for finite checks, Lean.ofReduceBool and Lean.trustCompiler. No sorryAx appears in successful outputs. This is a machine-checked proof of the **combinatorial implication from the finite checks**, not yet a full Lean certificate of all 76,990 C++ calculations. The local predicate mathematics and the exact code have been independently audited and checked; each bulk exclusion still requires individual certified computation or an independently verified formal checker if end-to-end kernel verification is desired.

## Reproduction

The ZIP includes stage50/ and the Stage49 reference projection tables under stage49/. From stage50/:

    g++ -O3 -std=c++17 independent50.cpp -o independent50
    g++ -O3 -std=c++17 first50.cpp -o first50
    for i in 0 1 2 3 4 5 6 7; do
      ./first50 10000000 < firsttask$i.txt > first_$i.csv
      ./first50 10000000 < roundtask$i.txt > round_$i.csv
      ./first50 20000000 < round13task$i.txt > round13_$i.csv
      ./independent50 40000000 < afftask$i.txt > aff_$i.csv
      ./independent50 30000000 < roottask$i.txt > root_$i.csv
    done
    for i in 0 1 2 3 4 5 6 7 8 9 10; do
      ./independent50 40000000 < new17task$i.txt > new17_$i.csv
    done
    python3 make_fullcoverage50.py
    lean Logic50.lean
    lean BitsAudit50.lean
    lean -o FullCoverage50.olean FullCoverage50.lean
    LEAN_PATH=. lean -o Compose50.olean Compose50.lean
    LEAN_PATH=. lean FinalChain50.lean

The core proof path is reproducible with make_fullcoverage50.py, which does not read Stage45 files. The optional audit50.py and make_coverage50.py are historical comparisons and expect the earlier Stage45 ZIP extracted as sibling stage45/. Stage49 reference tables provide labels and statuses only; every excluded row used in the new route is independently reproduced. The generated task files and all output CSVs are included, so it is straightforward to run a different implementation against exactly the same finite problem. For an independent check of raw chart generation, make_fullcoverage50.py constructs initial labels and child sets mathematically, validates every input representative and compares all keys exactly before encoding flags.

## Next priority

The finite closure is now much less dependent on incremental prior results. Before submitting a final theorem, freshly rebuild the earlier Mathlib structural theorems, import the analytic cap as an explicit external theorem or formal proof, and replace the eight remaining Rejects premises in FinalChain50 with a verified modular search/certificate. The wider Erdős problem still has other patterns and branches; a statement about the restricted family must not be presented as a solution of all #850.
