# Stage 60 — cubic/nonic projected frontier, streaming CRT and independent growth

## Scope
Continues the independent exact modular investigation of descending u=3 and u=9 from Stage59. The classical cubic Padé claim from Stage37 is not assumed. The original structural reductions are inherited; this is not a proof of the complete Erdős problem. The large bulk exclusion searches remain C++ computations, not yet individually certified by Lean.

## Streaming the refinement by 13
At m=665280 there are 1302 pending labels (343 cubic, 959 nonic), including 321 prior node limits. All 1302 parents were processed and all 18,228 children covered (13 affine and 1 growing per parent). Unlike the earlier repeated traversal of every child, stream60 enumerates the parent residues once and transports J by the Bézout scalar lambda, as in Stage45/55. It enumerates the complete k² digit space for each child and all new auxiliary primes l with l-1 dividing the child period and l<10^8. The parent modulus is tested with all available primes, not only those in the previous fixed plan. Early candidate seeds can find witnesses, but never prove exclusions.

The alternate mask60 maintains the remaining CRT digit pairs at each prefix, eliminating a branch only if no digit pair can survive. Given n coprime to k, the reconstruction is the unique number less than n*k with its two residues modulo n and k. Transport60 proves this uniqueness and combines it with the original signed-determinant transport theorem in Lean. In the actual data lambda is a unit modulo m and maps both chart components to their child components. The old prime conditions transport modulo l-1 by taking a power; the exact candidate arithmetic is retained.

| Step | Excluded | Modular witnesses | Limits |
|---|---:|---:|---:|
| Initial streamed 13 refinement, 18,228 children | 17,988 | 32 | 208 |
| Prefix-mask rerun of 224 children | 182 additional | none additional | 26 remaining globally |
| Reordered independent direct searches of the final 26 affine children | 26 additional | 0 additional | 0 |
| Final period 8,648,640 | 18,196 | 32 | 0 |

All 32 witnessed residues were independently checked in Python with direct subgroup exponentiation, all relevant primes and the stronger determinant filters. No LIMIT was counted as an exclusion. The one exceptional nonic chart A=120, z=3607 was processed independently under projection by 17: all 18 children were excluded, and all 18 finite exclusions independently compiled in Lean (Cert60). After this the period-13 frontier contains only 31 large charts.

All 31 large chart divisors A lie in {720720,1081080,1441440,2162160,2882880,4324320,8648640}. In particular 360360 divides B and B>=720720, provided the bulk exclusions hold. Since a is odd, at least 5 and coprime to B, this implies a>=17 and 32768 divides E=t-u. Divisibility60 proves these implications in Lean, with the remaining label membership as an explicit condition.

## Independent projection by 17
The 31 large roots yield exactly 558 children. After direct recovery of all affine limits:
- 542 are excluded, namely all 527 affine children and additionally 15 growing children.
- 12 growing children have independently verified modular witnesses and 4 growing children have unresolved computational limits.
- Therefore 15 period-13 root charts are eliminated. All **16 remaining roots force 17|B**. It is not necessary to resolve the 4 growing limits for this divisibility implication.

For these 16 roots A is one of 1,441,440; 2,162,160; 2,882,880; 4,324,320; 8,648,640. All are divisible by 720720, and none contains 17,19,23 or41. Thus 12,252,240 divides B and B>=24,504,480. Projection60 proves the exact status-table coverage (all affine labels excluded, conditional on computational arithmetic), the bound, and the following proposed final implication:

If projections by 19,23,41 independently force these primes to divide B, then
A*17*19*23*41 divides B; hence B >= 439,046,768,160 > 420,000,000,000,
contradicting Stage58's cap. No joint product period is needed.

## Lean verification
Transport60: exact CRT reconstruction, uniqueness and determinant transport (standard axioms only). CoverageCore60 and 14 Audit60 modules: exact child labels, valid primitive representatives, transport units and the parentComplete requirement for every initial exclusion. Coverage60 proves there are 1302 distinct parents and 18228 recorded children, with exact initial status counts. Cert60 independently checks the 18 terminal anomaly children with the original Lean finite checker and stronger combined necessary binary filters. Divisibility60 and Projection60 prove the numerical conclusions conditional on the supplied chart status. All axiom logs contain no sorryAx. Native finite checks use Lean.ofReduceBool and Lean.trustCompiler. Coverage validation does not substitute for formally certifying all bulk arithmetic exclusions.

## Reproduce
Use Lean 4.24.0, Std only, with the previously compiled stage50/Logic50, stage51/Sieve51, stage55/Arithmetic55/Binary55/Good55, stage54/Dyadic54 and stage59/Binary59/Good59 on LEAN_PATH. Extract lean_audits60.zip and compile CoverageCore60, all Audit60_*, Coverage60, Transport60, Cert60, Divisibility60, Projection60 and Projection19_60 if present. The raw archives contain all tasks, tables and frontiers. Extract them alongside the C++ and Python sources. The previous stage59 raw_retry59.zip must be extracted alongside stage59 scripts. Run bash reproduce60.sh or run the audit scripts on the existing data instead of rerunning expensive calculations.

Caution: This is independent exact arithmetic computation plus formal structural verification, not a fully Lean-certified global exclusion. All conclusions about B depend on the earlier branch reduction and correctness of the bulk exclusions.

## Independent projection by 19 (complete)
All 304 affine children of the 16 remaining original period-13 roots have been excluded in direct adaptive searches. No witnesses or limits remain among these affine children. Thus all 16 charts also force 19|B, independently of projection by 17. The combined divisibility is 232,792,560|B and B>=465,585,120. Projection19_60 checks the exact 304 affine labels in Lean and proves the numerical implication. The remaining planned projections are 23 and 41; success would reach the strict 420-billion bound as in Projection60. The raw19 archive provides all completed searches and task files.
