# Joint primary-mask lifting with exact local valuation and unit cosets

Continuation of [PR 269](../saturated_order_certificates/README.md) (saturated order certificates) and [THUE_RANK](../THUE_RANK.md) (prime-degree support uniqueness). We now retain higher primary digits of the exponent changes, and require all three coordinates to be compatible with a **single center residue** at each prime-power modulus, including the modulus prime's own valuation and remaining unit. This produces height-independent certificates on some supports where the preceding saturated rank alone fails. It is not a proof of global injectivity.

## 1. Exact projection modulo higher powers

Fix center N≥3 with ordered support sets S_i of N+i, i=-1,0,1. If M is another match (on either side of N), write z_ip=v_p(M+i)-v_p(N+i). Let ell be a prime and L=ell^k.

Use all primary order equations of PR 269 from the support primes outside S_i. Choose H≥k also at least the largest order exponent h_q; multiply each equation by ell^(H-h_q) to make a common modulus m=ell^H. Thus B_i z_i=0 mod m is required. Diagonalize over Z/mZ by invertible row/column operations,
```
 U B_i V = diag(ell^v_1,...,ell^v_j,0,...,0),  v_a<H.
```
Exactly the following masks are the projections of this kernel modulo L:
```
 z_i = V w mod L;
 w_a in ell^min(k,H-v_a) Z/LZ for a<=j,
 w_a arbitrary for a>j.
```
Necessity follows by cancellation of the diagonal pivot. For sufficiency, each prescribed projected coordinate lifts to a multiple of ell^(H-v_a) (choose zero when H-v_a>k), and each free coordinate lifts freely. Multiplication by V is invertible. This gives an exact generation count L^n / ell^(sum min(k,H-v_a)). The generation is complete for the primary congruences, not sufficient for a matching integer.

By the established pairwise Thue/Størmer theorem, in a nontrivial match **at least two** of the three masks must be nonzero modulo ell. The reason is that two zero masks modulo ell mean that both corresponding rational coordinate ratios are ell-th powers. This necessary condition is inherited from THUE_RANK and is independent of the spectral approach.

## 2. A local rule which also uses the prime at its own position

Consider a prime power Q=q^s, and a trial residue m for the unknown center modulo Q. Let a=N+i, v=v_q(a), and t=v_q(m+i) truncated at s. Fix the projected change vector z_i modulo L, represented by 0≤z_p<L. We must have all the following.

* If q∉S_i, require t=0. If q∈S_i, require t≥1.
* If t=s, accept this position's local test when q∈S_i: the true valuation is unknown and may exceed s. We deliberately do **not** fill in a missing unit or force an exact valuation.
* For t<s and q∈S_i, require t≡v+z_q mod L.
* For t<s, let Q'=q^(s-t). The unit (m+i)/q^t modulo Q' belongs to the unit L-th-power coset of
```
 C = (a/q^v) * product_(p in S_i, p != q) p^z_p  mod Q'.
```

This last condition follows by writing each true exponent change at p≠q as z_p+L w_p with w_p∈Z. After removing the actual q-powers from both entries, the quotient of their units equals the indicated product times an L-th power of a rational number whose numerator and denominator are coprime to q. Its reduction modulo Q' is an L-th power of a unit. The valuation condition handles the omitted q factor exactly at every known valuation. The rule is also valid at 2, even if both endpoints contain 2: it treats each position separately and then imposes the same m.

The code enumerates unit cosets directly in the finite group (Z/Q'Z)^×. No cyclicity assumption at powers of 2 is used. At an external prime q the test reduces to t=0 and the usual unit coset condition, now modulo arbitrary prime powers.

For each projected mask and each of the three positions, record a bitset of admissible residues m modulo Q. A triple of masks survives Q **only if the three bitsets intersect**. The identical exponent masks must survive every tested modulus. Residues at different prime powers are allowed to vary; permitting that variation can only weaken the test. In particular survival does not prove that there is a positive integer partner.

## 3. Lifting only the surviving triples

At k=1, enumerate the three exact projected masks and impose the pairwise-power obstruction, then perform the joint local tests. For k>1, generate the masks modulo ell^k from the exact primary kernel, but keep only triples projecting to one of the surviving triples at level k-1. Retest the full local valuation and unit constraints at the larger degree.

Every genuine match contributes a consistent mask triple at each level, by reduction of its actual integer exponent changes. Thus if any level has no surviving triples, there cannot be another start with the given ordered supports, at **any** height. Neither an upper bound on the partner nor the spectral inequalities are used.

Implementation limits are explicit: if a position or a complete lift would require more than 50,000 masks/triples, the level is skipped. A skipped level never produces an exclusion. The code checks primes below 200 and their largest powers at most 256, choosing nontrivial unit orders and support prime powers. The chosen degrees are ell=2 up to k=3; ell=3,5 up to k=2; and ell=7,11,13 at k=1. These are experimental search choices, not a completeness assertion for all possible supports.

## 4. Verification

The exact projection is compared with independently enumerated finite-ring kernels at multiple projection levels. The bitset rule is compared with direct enumeration of actual unit powers, independently of coset labels, at every residue of the test moduli, including powers of 2 and supporting primes. The code then compares the joint certificates on the centers surviving all six degrees of the saturated rank test in PR 269. A high-center test uses only complete prime factorizations accepted by the earlier recursive primality certificates. All interval comparisons at small height are method comparisons, not newly solved ranges.

Mask.lean checks the finite product identity that justifies removing the higher exponent digits, the unit coset implication after clearing denominators, nested projections, and common residue necessity. The diagonalization is independently verified by the matrix identity in the program, and the external pairwise-power obstruction is inherited from THUE_RANK. No external spectral premise is used. The order and local-mask combination is uniform in the proposed partner, but the existence of a support with surviving local masks remains a genuine obstacle.


## 5. Verified comparison and final residual via small Thue witnesses

[CI 53326087807](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53326087807) passed 225 exact higher-digit projection audits, 8,820 independent local bitset audits, and seven named Lean theorems (standard axioms only).

| Test | Center supports excluded in 3..10,000 |
|---|---:|
| Prior saturated rank, six degrees | 8,713 |
| Joint local masks at first degree | 1,258 additional |
| Lifting to higher primary degrees | 26 additional |
| Residual after these tests | 1 |

The remaining center is N=415, with entries 414=2·3²·23, 415=5·83 and 416=2^5·13. Enlarging the prime limit to 2,000, prime-power limit to 4,096 and degree limits still does **not** make every local mask vanish. This illustrates the local method's limitation. At ell=3, k=1, however, the focused local tests leave exactly three exponent-mask triples, ordered by prime bases (2,3,23), (5,83), (2,13):
```
 ((1,2,0),(1,2),(2,0))
 ((2,2,2),(1,1),(2,2))
 ((2,2,2),(1,2),(2,0))
```
We independently reproduced the three-element result by direct JavaScript BigInt modular enumeration, without the Python bitset implementation. Adding the corresponding exponents of N+i modulo 3 gives the cube-free coefficient triples
```
 (276,25,26), (3,172225,2), (3,25,26).
```

**Uniform small-witness rule.** For a surviving cubic mask pair with distinct coprime coefficients A,B, if 0<|A-B|≤3 and (A,B) is not one of (1,2),(1,3),(2,5) up to order, then (1,1) already solves the binomial Thue inequality |A x³-B y³|≤3. [Bennett–Pink–Rábai, Theorem 1.4](https://publi.math.unideb.hu/paper/1813/download/10_5486_PMD_2013_5754.pdf) implies that this is the unique positive solution. Thus any actual match in that mask pair has its two entries equal to A,B exactly. Check their required difference and the full support of the resulting center; if either fails, the whole mask pair is impossible regardless of partner height. The external theorem's exceptional list is tested explicitly, not ignored.

In the first and third triples, the adjacent center/right coefficients (25,26) force M=25, which lacks prime 83 at the center. In the second, the left/right pair (3,2) has a unique positive small-inequality witness (1,1), whose signed difference is -1 rather than 2. Thus all three residual masks are impossible. Combining the prior saturated ranks, the joint tests, and these two nonexceptional Thue coefficient pairs certifies **all 9,998 support triples** in the comparison. Every support is certified against partners at arbitrary height, not only against the other members of the sample. This interval was already covered by earlier search and is a comparison of proof mechanisms, not a new exclusion range.

## 6. Individual high centers

The high-input sample using certified factorizations found two saturated-rank survivors and excluded both by joint masks (neither needed higher mask digits):
```
 N = 10000000000000000297649
     left:   2^4 * 11 * 19 * 73 * 101 * 4159 * 28813 * 3384637
     center: 2526784303 * 3957599383583
     right:  2 * 3 * 5^2 * 7 * 8573 * 1110907444746241
     cube masks: 1940 -> 324 -> 27 -> 18 -> 12 -> 6 -> 0 (final q=61).
 N = 10000000000000000892913
     left:   2^4 * 73181 * 1183157 * 7218372671
     center: 3 * 11 * 56783 * 5336637779446367
     right:  2 * 899863 * 5556401363318639
     parity masks: 1 -> 0 (final q^s=5^3).
```
All listed exact products were independently reconstructed and the prime factors were certified recursively in the CI (see the primality procedure imported from PR 269).

For the second N, an independent exact direct enumeration of primary exponent residues gives the parity projections
```
 left (2,73181,1183157,7218372671):
       {(0,0,0,0),(1,0,1,0)}
 center (3,11,56783,5336637779446367):
       {(0,0,0,0),(0,0,1,0)}
 right (2,899863,5556401363318639):
       {(0,0,0)}
```
At least two nonzero masks are required, so the unique triple is (1,0,1,0), (0,0,1,0), (0,0,0). Modulo 5 its required unit square classes from left to right are (nonsquare, square, square): N mod 5 is 3, and the respective representatives are 3,4,4 mod 5. Since q=5 is absent from all supports, M mod 5 must be 2 or 3. Neither gives the required three square classes. This proves the individual exclusion already modulo 5. A second independent BigInt implementation verified the entire parity projection and the empty joint residue set modulo 125.

These are two exact individual exclusions with no spectral input, not a certified interval at 10^22. They illustrate the value of coupling the previously nontrivial projected kernels.
