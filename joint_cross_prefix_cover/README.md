# Joint cross-prefix cover: both centers, with no factorization of their entries

This follows [PR 267](../global_seventh_power_cover/README.md). Instead of recovering N and then factoring N-1,N,N+1, the high powers of **both** centers transmit congruences to the opposite center through their common support. This gives a factorization-free (of the triples themselves), sublinear-in-X conditional search for **all matching pairs** with larger center in [X,2X), not just a sparse set of possible larger centers. For the very comparable regime the exponent is 4/9. It still does not constitute a uniform exclusion or a solution of #850.

## 1. Prefixes from changes, not merely large valuations

Write 2≤M<N, T=log N, U=log M, d=log(N-M), and e_i(p)=v_p(N+i), f_i(p)=v_p(M+i), i∈{-1,0,1}. In a match both exponents are positive at each support prime. Define
```
 Q_g^+ = product_(i,p:e_i>f_i) p^floor((e_i-f_i+1)/g),
 Q_h^- = product_(i,p:f_i>e_i) p^floor((f_i-e_i+1)/h).
```
For g≥2, g floor((delta+1)/g)≥(delta-(g-2))_+, and the exponent g floor((e-f+1)/g)≤e. Analogously for the other direction. Thus (Q_g^+)^g≥exp(I_(g-2)) and (Q_h^-)^h≥exp(J_(h-2)), with I,J the changed-exponent tails of [PR 264](../joint_valuation_spectral_gap/README.md). These are genuine high increases and decreases, not simply arbitrary powers of the entries.

At odd p there is only one possible position, so **no odd prime can divide both Q_g^+ and Q_h^-**. At 2 a rise and a fall at opposite endpoints are possible; we deliberately allow this and transmit no cross congruence at 2. Within each one-sided product a nontrivial block p^g (g≥2) can only occur at one position.

Each prime power p^k of a selected prefix q|Q_g^+ means N+i≡0 mod p^(gk); termwise equality also implies M+i≡0 mod p. Similarly a prefix r|Q_h^- gives the reverse congruences. This is the essential extra information absent in the one-center cover.

## 2. Exact joint CRT and uniform chart exclusions

Let R_o(q)=rad(q)/gcd(rad(q),2), the odd radical. For one upper prefix q and lower prefix r, first discard gcd(R_o(q),R_o(r))>1: such a chart is impossible at **all** heights. For each q assign each distinct prime power to one of the three positions and recover a residue a mod q^g. For each r recover b mod r^h in the same manner.

The cross congruences now become the two independent ordinary CRT systems
```
 N = a mod q^g,   N = b mod R_o(r),
 M = b mod r^h,   M = a mod R_o(q).
```
They are legitimate coprime systems because the odd prime bases of q,r are disjoint. They have moduli q^g R_o(r) and r^h R_o(q). If no lower prefix is required, use r=1, b=0 to retain the upper-to-lower transmission only. This handles separated centers. Every representative within its interval is enumerated: the moduli need not exceed the heights. The CRT itself needs only prefix factorizations; there is no assumption of independence or random distribution.

As in PR 267, if (Q_g^+)^g>N^a with a>0, the threshold is L=floor(X^(a/g)). Take the smallest crossing prefix in decreasing prime order. It has q>L, q/minprime(q)≤L, and
```
 q ≤ max(L², floor((2X)^(1/g))).
```
For the lower side with (Q_h^-)^h>N^b, threshold floor(X^(b/h)) and M≤Y=O(X^t), the same argument gives r≤max(floor(X^(b/h))², floor((Y+1)^(1/h))). Notice the second term: it cannot be ignored when the lower tail is small.

All actual matches in a certified height range occur in at least one such chart. The final support comparison needs no integer factorization: to decide whether every prime of positive integer x divides y, repeatedly replace x by x/gcd(x,y), rejecting if the gcd is 1 before x reaches 1. Compare both directions at each of the three positions. There are at most log_2(x) productive iterations. This is an exact test by unique factorization.

## 3. Weighted radical bound gives a genuinely joint counting estimate

The crucial elementary saving comes from the odd radicals transmitted to the opposite side. For every fixed epsilon>0,
```
 C_epsilon = sum_(n>=1) 1/(n^epsilon R_o(n))
           = (1-2^(-epsilon))^(-1)
             product_(p odd) (1+p^(-1-epsilon)/(1-p^(-epsilon))) < infinity.
```
The product converges absolutely by comparison with the sum of n^(-1-epsilon). Thus sum_(n≤Z)1/R_o(n)≤C_epsilon Z^epsilon. For k≥2 and 0<epsilon<k, the same convergent series gives
```
 sum_(n>L) n^(-k)/R_o(n) ≤ C_epsilon L^(-k+epsilon).
```
This also covers powers of 2; no unjustified squarefree approximation is used.

For q,r in the respective prefix ranges there are at most 3^(omega(q)+omega(r))=X^o(1) assignments, as in PR 267. Each contributes no more than
```
 (1+X/(q^g R_o(r))) (1+Y/(r^h R_o(q)))
```
pairs of representatives. Put A=max(2a/g,1/g), B=max(2b/h,t/h), and Y=O(X^t). Expanding the product and summing, using both the ordinary tail sum and the weighted radical bounds, gives four exponent contributions including chart-loop overhead:
```
 E = max( A+B, 1-(g-1)*a/g, t-(h-1)*b/h, 1+t-a-b ).
```
The exact factorization-free pair cover therefore costs O(X^(E+o(1))) arithmetic operations including the final repeated-gcd tests (integer arithmetic has polylogarithmic cost). Factoring all bounded prefix integers via a smallest-prime-factor sieve costs O(X^(max(A,B)+o(1))). Even rejected charts are included in the chart-loop bound. This is a conservative deterministic upper bound, not an expected running time.

With r=1 the analogous estimate is
```
 E_sep = max(A, 1-(g-1)*a/g, t, 1+t-a).
```
Unlike generating two unrelated sets of centers and taking their Cartesian product, these estimates use the congruence of each high-power prime at the opposite center. The pair cost includes no general integer factorization of the centers' entries.

## 4. Explicit coverage of every height ratio

As in PR 264, the spectral inequalities are **external premises** (the generic single-row input); we do not claim to verify them here. For log N≥100000 they yield
```
 I_2 >= .91034 T - 620 > .904 T;
 I_5 >= .83358 T - 869 > .824 T;
 J_2 >= .91034 U + 6.2603(U-d) - 620;
 J_5 >= .83358 U + 8.6087(U-d) - 869.
```
Because d<T, each lower bound at U≥sT implies J_2/T≥7.17064 s - 6.2665 and J_5/T≥9.44228 s - 8.61739. Only ratios s≥7/8 use the lower spectral rows, so the argument-size condition for those rows is comfortably met. For each band with log M/log N≤t we have M≤(2X)^t. The following rational choices give a complete cover:

| log M / log N range | g | a | h | b | exponent E |
|---|---:|---:|---:|---:|---:|
| ≤ .875 | 4 | .904 | — | — | .971 |
| .875–.88 | 4 | .904 | 4 | .007 | .969 |
| .88–.90 | 4 | .904 | 4 | .043 | .953 |
| .90–.95 | 4 | .904 | 4 | .187 | .859 |
| .95–.99 | 7 | .824 | 4 | .545 | .621 |
| .99–.996 | 7 | .824 | 7 | .730 | .444 |
| .996–1 | 7 | 7/9 | 7 | 7/9 | 4/9 |

The table includes strict safety margins at log N=100000. At the final band J_5/T≥.78712088>7/9. Taking a=b=7/9 deliberately lowers the two thresholds to balance the chart count against the double-representative contribution. The comparable branch thus requires O(X^(4/9+o(1))) operations, while the worst-case global bound in this table is O(X^(.971+o(1))). This last bound is better than linear in X **for pairs without factoring the triple entries**, not necessarily better than the previous one-sided cover coupled with a fast external integer factoring algorithm. No claim is made that either algorithm is feasible at the astronomical spectral threshold.

This is a uniform algorithm on sufficiently high dyadic bands; it is **not** a uniform proof of nonexistence. A positive exponent and an unbounded interval of X remain. The primary next challenge is to use the exact support restrictions on the surviving cross-residues to force a contradiction independent of height. In particular the overlap rule alone cannot exclude charts with disjoint high-rise and high-fall primes.

## 5. Verification

The Python generator factors only bounded prefix integers, derives the cross CRT systems and tests all representatives by repeated gcd. In small independent audits, the direct oracle computes exact shared-position exponent changes for every pair, including pairs that are not full matches. Comparing the complete sets after filtering by the direct predicate makes these tests nonvacuous. The p=2 swapped-endpoint example (N,M)=(7,5) checks the exceptional overlap handling. Exact rational arithmetic independently verifies every threshold and cost in the table.

Joint.lean checks both block inequalities (for fourth and seventh blocks), the opposite-direction exclusions, gap divisibility, spectral numerical margins, and exact rational cost exponents. The analytic weighted-radical convergence and CRT completeness proofs are given above; the underlying spectral input remains a separate hypothesis.

The adaptation from decreasing-prime high-power prefixes to cross-prefixes is based on the prefix approach of [the four-consecutive preprint, §3](https://hexagonmath.org/pdf/2612.04228v2). This note neither asserts a proof of the spectral theorem nor a solution of #850.

[GitHub Actions 53322582248](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53322582248) passed all 35 nonvacuous exact band comparisons (37,914 predicate occurrences, including 16,229 two-direction occurrences), the three small full-scan regressions, the rational cost table, and all ten named Lean lemmas (standard axioms only). These tests do not verify the spectral premises or solve the unbounded problem.
