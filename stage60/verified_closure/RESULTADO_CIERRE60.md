# Stage 60 — finished cubic/nonic computational closure (31 December 2026)

GitHub Actions run 53019476816 at commit 925112e5e9265dc243a3544a7f71273ff3200c70 completed successfully: all eight exact arithmetic shards and the aggregate Lean check. This archived summary ZIP has SHA256 ffc4335305d1fc42232fbba2b63d5e670b0e9c9f588fde87b36f8902043fef11, matching GitHub's artifact digest (artifact 18352108043).

Final independent projections:
- 368 affine labels by 23: all EXCLUDED.
- 464 affine labels by 29: all EXCLUDED.
- 124 affine labels by 31 for the four smallest-A roots: all EXCLUDED.
- Total 956, no WITNESS, LIMIT or missing label.

The previous stage had established 17|B and 19|B in every one of the 16 remaining original charts, provided the bulk computations are correct. Hence the final projected exclusions imply 23|B, 29|B and, when A=1441440, 31|B. The products A*17*19*23*29 for A≥2162160 or A*17*19*23*29*31 for the smaller charts contradict B<420000000000. Stage60.fivePrimeClosure60 verifies this arithmetic implication in Lean.

ClosureCoverage60.lean, generated from the final table, checks exact coverage and uniqueness of the 956 affine labels and primitive representatives. This theorem and the product theorem passed on the independent GitHub runner, with no sorryAx. The downloaded ZIP's hash, table coverage, completed EXCLUDED flags, and zero pending labels were also rechecked independently on the research machine; the coverage module was compiled locally again.

**Scope:** conditional computational exclusion of descending u=3 and u=9 in the restricted original Family850. The inherited original structural reductions and the validity of all bulk C++ arithmetic comparisons have not yet been individually connected to a complete Lean theorem for these two exponents. This is not a solution of all Erdős #850 and does not exclude the inverse orientation. The separate Stage57 u=5,7 genuine recompilation is not affected.

Run: https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53019476816
PR: https://github.com/mateocebrian2-afk/erdos-850-research/pull/156
