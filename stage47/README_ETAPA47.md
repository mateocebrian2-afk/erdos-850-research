# Stage 47 — uniform dyadic congruence and forced affine refinement

Research directed by Mateo Cebrián Fraile, AI-assisted. Builds on stages 45–46 (PR #143). This is a conditional partial result for the descending branches u=5 and u=7, not a resolution of Erdős #850.

## Result

Subject to the earlier analytical cap and complete prior reductions, a candidate in either branch must satisfy
`a >= 37`, `2^35 = 34,359,738,368 | E`, where E=t-u.
The 105 stage-46 charts still represent the frontier for arbitrary a; the result excludes fixed values of a, not the whole charts.

### Uniform dyadic identity

Let E=2^(a-2)k. For a>=7, L_a=(3^(2^(a-2))-1)/2^a satisfies L_a=61 mod 64, by squaring. With the previous divisibility and inequalities (p odd, 16|b, c>=a+6) we have p^b=1 mod 64. Reducing the exact identity 3^E(1+2^a p^b)^u=1+2^c p^d modulo 2^(a+6) gives 61k+u=0 mod 64. Thus k=23 mod 64 for u=5, and k=45 mod 64 for u=7. In particular v_2(E)=a-2. See DyadicUniform47.lean for the proof, with its explicit hypotheses.

### Affine chart restriction

If a prime k divides a, then gcd(a,B)=1 excludes the chart with A'=kA (because A'|B). For k not dividing the current period m only the k affine children A'=A, z'=z+i(m/A), 0<=i<k, remain. See Affine47.lean. With 5040|B and gcd(a,B)=1 the only candidates 17<=a<37 are 17,19,23,29,31.

## Exhaustive fixed-a computational checks

The direct sieve used exact modular arithmetic and the weaker necessary constraints J+Sa=0 mod gcd(A,m), E=0 mod gcd(m,32768), along with the earlier modular predicates. No exclusions rely on the stronger new dyadic formula. Fixed-a prefix sweep: 2,100 cases (all odd 17<=a<=101 coprime to A), 1,802 exclusions and 298 projection witnesses; the reported M column is the original chart period 8,648,640, while the actual prefix stops at 4,324,320. A WITNESS is not an integer solution.

| a | parent charts surviving prefix | affine children | initially surviving |
|---|---:|---:|---:|
|17|8|136|0|
|19|16|304|0|
|23|16|368|0|
|29|16|464|0|
|31|16|496|2|

The first 1,272 affine children were also checked using a different traversal (parent enumeration followed by masks), sharing the original modular predicates. The initial limits for a=17 are resolved by reordered direct searches and masks. Both a=31 witnesses were exhaustively refined by auxiliary 17, 19, 23; 80 child rows, 78 exclusions and two intermediate witnesses, all terminal descendants excluded. No terminal LIMIT or CAP was used in those five fixed-a exclusions.

The script summary47.py checks exact input and child coverage, including the independent traversal and the two a=31 refinement trees. It does not itself prove each modular predicate or exclusion.

Exploratory files further_37.csv, further_41.csv and further_43.csv preserve the next completed affine searches: 4, 13 and 1 witnesses respectively. The next step is to propagate the complete parent residue sets and refine these 18 witnesses. Other exploratory files (dyad_*, affine_37 etc.) may be partial or contain superseded LIMIT/WITNESS rows; they are not certificates for the conclusion. No result for a=47 is claimed.

## Verification and reproduction

Lean 4.24.0, Std only: DyadicUniform47.lean and Affine47.lean compile (13 theorem reports, no sorry or added mathematical axioms). Native_decide checks the finite list of candidate a's; high37 proves the conclusion from their exclusion and the stated hypotheses. The millions of local modular checks remain C++ computations, not yet individually Lean-certified. The analytical cap B<10^12 and earlier stages' coverage are inherited assumptions; this report does not independently establish them.

From stage47/ with stage45/sieve45.cpp next to it, run:
```sh
python3 summary47.py
lean DyadicUniform47.lean
lean Affine47.lean
g++ -O3 -std=c++17 fixedA47.cpp -o fixedA47
g++ -O3 -std=c++17 affineMask47.cpp -o affineMask47
g++ -O3 -std=c++17 tailMask47.cpp -o tailMask47
./fixedA47 2000000 10 < task0.txt
./affineMask47 < checktask0.txt
printf '5 31 8648640 0\n' | ./tailMask47
printf '7 31 8648640 12\n' | ./tailMask47
```
The task files, direct and mask implementations, output CSVs, logs, original frontier and Lean modules are included. Stage45 helper is bundled for standalone compilation.
