# Global seventh-power prefix cover of large possible matching triples

Continuation of [PR 266](../crt_small_root_reconstruction/README.md), but **the gap and the prime support are no longer inputs**. We obtain a provably exhaustive sublinear candidate generator on each dyadic height interval, conditional on the spectral input of PRs 263–264. The enumeration adapts the decreasing-prime prefix method of the [four-consecutive preprint, §3](https://hexagonmath.org/pdf/2612.04228v2), to an exponent threshold below the height. The resulting cover and counting estimate are elementary once the sixth-excess bound is given. This is not a solution of #850.

## 1. Seventh powers from the sixth-excess certificate

Let 2 ≤ M < N be centers of triples with termwise identical prime supports. Set T = log N, e_i(p)=v_p(N+i), f_i(p)=v_p(M+i), i∈{-1,0,1}. By the conditional bound (3) of [PR 264](../joint_valuation_spectral_gap/README.md), for T≥100000,
```
 I_5 = sum_(i,p) max(e_i(p)-f_i(p)-5,0) log p
     ≥ .83358 T - 869 > (103/125) T.
```
Since f_i(p)≥1 at a support prime, max(e_i-f_i-5,0) ≤ max(e_i-6,0). For every integer e≥0 we have
```
 max(e-6,0) ≤ 7 floor(e/7).
```
This uses blocks of size **7**, not 6. Define
```
 Q_7(N) = product_(i,p) p^floor(e_i(p)/7).
```
Then Q_7(N)^7 > N^(103/125). Each prime with a nonzero quotient floor(e/7) occurs in only one position, since two distinct positions differ by at most 2 and p^7≥128.

The reduction uses only the absolute upper triple's sixth-excess estimate; the cross-fraction spectral extension is not needed. The generic spectral single-row input remains a hypothesis, not a local Lean theorem.

## 2. A global cover using only X

Fix integer X≥2, consider all N in [X,2X), and put L=floor(X^(103/875)). Assume Q_7(N)>L. In decreasing order list the prime factors of Q_7(N), with repetitions, and stop at the very first prefix q>L. Write q=ap with last prime p. The preceding product a≤L.

* If a=1, p^7 divides one entry of the triple, so q=p≤floor((2X)^(1/7)).
* Otherwise every factor in a is at least p, hence p≤a and q≤a²≤L².
* The least prime factor of q is p, so q/p≤L. In particular no position or unknown exponent must be supplied.

It follows that the single interval
```
 L < q ≤ max(L², floor((2X+1)^(1/7)))
```
contains a witness for every center. Enumerate q in this interval, rejecting q/minprime(q)>L. For each q factor it into powers p^k. For each factor p^k try the three possible congruences N≡-i mod p^(7k), i∈{-1,0,1}. These moduli are coprime. CRT gives one residue class modulo q^7 for each assignment. Keep all representatives in [X,2X). This is not the previous single-residue argument: q^7 may be smaller than X, and **every representative in the band** is needed.

Conversely every returned candidate has Q_7(N)≥q>L, because all its prescribed prime powers divide the specified positions. Thus the deduplicated output is exactly the set of centers satisfying Q_7(N)>L, for any X (irrespective of whether the spectral hypothesis applies). This gives a complete cover of the forced high-power centers, with no gaps, support sets, exponents, or actual triple supplied. The predicate is necessary, not sufficient, for a match.

## 3. Quantitative size of the cover

Write beta=103/875. The q range is O(X^(2 beta)+X^(1/7))=O(X^(206/875)). For each q the number of CRT assignments is 3^omega(q)=X^o(1) uniformly in that range: multiplying r distinct primes gives at least (r+1)!, so r=O(log X/log log X). Each assignment has at most 1+X/q^7 representatives. Consequently even counting duplicates, the total number of representative visits is
```
 <= X^o(1) ( O(X^(2 beta)) + X * sum_(q>L) q^(-7) )
 = O( X^(257/875+o(1)) ).
```
Here the integral bound sum_(q>L) q^(-7)≤1/(6L^6) and 1-6 beta=257/875≈0.2937143; 206/875 is smaller. A smallest-prime-factor sieve up to the cap, followed by CRT with polylogarithmic integer arithmetic, has the same asymptotic upper bound for **candidate generation**, excluding any subsequent general integer factorization. No random distribution assumption, no gap knowledge, no known support and no assumed independence are involved. It is an upper bound per height band, not a bound for unbounded global runtime.

For T tending to infinity one may take any alpha<.83358 using beta=alpha/7 (with the explicit lower threshold 869/(.83358-alpha)). The limiting exponent bound is 1-6*.83358/7≈.285502857, still strictly positive. In particular this is a global necessary-condition cover, not a contradiction.

## 4. Checking the other center after recovery

For a recovered N, factor its three entries and compute R=rad(N³-N). Reject immediately if R≥N, because each prime in the common support divides D=N-M<N. For R<N, every possible M is supported on the prime divisors of R. Enumerate positively generated R-smooth integers M<N, keeping M≥2; check all three signatures exactly.

The number of such M is N^o(1) uniformly once the support is factored. Indeed split support primes at sqrt(log N), counting at most sqrt(log N) small primes, each with O(log N) possible exponent values. For the other primes, each exponent unit costs at least half log log N in logarithmic height, so the sum of their exponents is O(log N/log log N). There are at most O(log N/log log N) distinct large primes because their product divides R<N. Stars and bars bounds their vectors by exp(O(log N/log log N)), while the small prime vectors cost exp(O(sqrt(log N) log log N)). Both are N^o(1). The recursion in check.py enumerates these integers exactly once by unique factorization. Test its partner sets against independently computed full ordered signatures.

This is an exhaustive way to verify a recovered larger center given its factorizations; its cost does not include finding these factorizations. A practical full search might use the recovered prime powers to reduce the remaining factoring inputs. We have **not** assumed a subpolynomial factoring algorithm.

## 5. Status and reproduction

Run python3 global_seventh_power_cover/check.py. The independent direct oracle computes the exact quotient exponents of every member of each small band. The tests compare the complete candidate sets, including repeated prime factors, intervals containing many representatives per residue, the single-prime case and the production exponent. Higher dyadic bands run the exact prefix generator only, to illustrate its output size; they do not prove an exclusion and they are far below the height at which the spectral bound has been justified. The partner search is independently compared with all pairs of centers through 1,000.

Cover.lean verifies the arithmetic truncation, spectral numerical margin, both prefix bounds, selected-power divisibility, and rational exponent balance. The external spectral theorem, unique factorization/CRT argument and analytic counting estimate are established or identified separately in this note, not claimed to be fully formalized.

For an actual global resolution we still need either a proof ruling out every such candidate uniformly (or a manageable effective final cutoff together with a certified scan), and verification of the external spectral input. In particular the threshold log N≥100000 and any enormous effective global height bound cannot be treated as computationally checked by these sample bands.


### Reproduced CI results

[GitHub Actions 53321469050](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53321469050) passed: 31 exhaustive band comparisons (4,526 candidate occurrences), 999 independent partner audits, and all eight named Lean lemmas (only standard axioms).

| X | Prefixes | CRT assignments | Distinct centers satisfying the production predicate |
|---:|---:|---:|---:|
| 2^20 | 5 | 33 | 37 |
| 2^30 | 15 | 111 | 523 |
| 2^40 | 51 | 435 | 4,080 |
| 2^50 | 177 | 1,653 | 46,296 |
| 2^60 | 607 | 5,943 | 384,816 |

These are exact necessary-predicate generator counts, not counts of matching triples. No band in the table attains the prerequisite spectral height, and no new exclusion is inferred from it.
