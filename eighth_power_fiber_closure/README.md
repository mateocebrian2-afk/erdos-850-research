# Eighth-power parent-fiber closure of the hard support N=7014144371276872831

Continuation of [PR 271](../certified_thue_pair_cover/README.md). Its adversarial high input was still open, even after the cubic join reduced 729 pairs to a weighted cover of 187 difficult Thue equations. We close this **one ordered support** by a different exact obstruction: primary degree 2, then 4, then 8. No spectral inequality, general Riemann hypothesis, or bound on the possible partner is used. It is not a global solution of #850.

## 1. Certified input and projections

Put N=7014144371276872831. The factorizations, checked with the recursive Lucas primality certificates of PR 269, are
```
 N-1 = 2*3*5*7*11*13*17*19*204751*3531757
 N   = 14207*493710450572033
 N+1 = 2^7*23*29*31*37*41*43*47*463*1867.
```
The support at each position has 10,2,10 primes, respectively. A hypothetical distinct center M gives integer exponent changes z_ip. For L=2^k, use the exact projected kernels constructed in [PR 270 §1](../joint_primary_mask_lifting/README.md). Their sizes per position are
```
 L=2 :       2, 1,     8
 L=4 :     128, 2,   256
 L=8 :   32768, 4, 65536.
```
The already established pairwise Størmer obstruction demands that at least two of the three position masks be nonzero modulo 2. Thus at degree 2 there are exactly seven initial triples. An independently implemented exact primary-ring diagonalization in JS/BigInt reproduces the projection sizes.

## 2. Parent fibers instead of explicit Cartesian products

At the next degree, group each position's masks by reduction to the preceding degree. For each surviving parent triple, let its three child lists be A,B,C. Represent its entire fiber by a mapping from a pair (a,b)∈A×B to a bitset of compatible indices c∈C, initially all of C. Fibers of distinct parents cannot contain the same child triple, because reduction uniquely determines the parent.

At a fixed prime-power modulus Q, compute the exact local valuation/unit bitset U_i(z) from [PR 270 §2](../joint_primary_mask_lifting/README.md). Update each pair record by
```
 T(a,b) <- T(a,b) intersect {c : U_-1(a) intersect U_0(b) intersect U_+1(c) != empty}.
```
The **same** third child index is preserved through every test. By induction the result is the exact subset of the full child fiber surviving the tested moduli. Deleting a fiber with no surviving record cannot delete a true match. Neither changing the order of tested moduli nor leaving some untested can invalidate a claimed exclusion.

For the large degree-8 lists, precompute each possible prime-power residue's truncated valuation t and its unit coset label modulo q^(s-t). Bucket the residues by the pair (t,label), storing each bucket as a bitset. A mask's unit label is calculated from its bases and allowed valuations, and its residue set is the union of the corresponding buckets, plus the single possible zero residue when the prime belongs to the position. This is exactly the earlier local test; the faster implementation merely avoids looping over every residue separately for every mask. Unit cosets at 2 are enumerated as a group rather than using an invalid cyclic-unit approximation.

The implementation has explicit caps of 100,000 masks at a position and 200,000 pair records across parent fibers. Exceeding a cap raises an error, not an exclusion. For this input the actual counts remain below both caps.

## 3. Complete degree-8 certificate

Use prime powers at most 4096 with prime below 2000. For degrees 2 and 4, test relevant even-order external unit groups and known support prime powers. Degree 2 retains its seven triples. Degree 4 starts with 28,672 lifts and leaves 273 triples.

For degree 8, lift these 273 triples. There are exactly 139,776 pair records representing **35,782,656** child triples. Test support prime powers first; for external prime powers we may safely restrict to those with unit-group order divisible by 8. The local program independently closes the whole fiber set. The significant reductions, also reproduced in a separate BigInt implementation, are:

| Modulus | Remaining triples |
|---|---:|
| Initial degree 8 | 35,782,656 |
| 2^12 | 7,241,728 |
| 73 | 1,744,896 |
| 89 | 385,024 |
| 97 | 73,984 |
| 113 | 21,952 |
| 137 | 5,824 |
| 193 | 3,120 |
| 233 | 1,528 |
| 241 | 416 |
| 257 | 136 |
| 281 | 58 |
| 313 | 32 |
| 337 | 12 |
| 353 | 10 |
| 401 | 2 |
| 409 | 0 |

All the arithmetic is exact. The two masks before the final test have (ordered as the prime factors in §1):
```
 left:   (0,6,4,4,2,2,7,5,3,1)
 center: (6,6)
 right:  (5,7,7,1,4,1,1,2,5,0) or (1,7,7,1,4,1,1,2,5,0).
```
At q=409, which is not in the support, the unit coset of an eighth power is characterized by its 51st-power label since 409-1=408=8·51. The three target unit representatives for the two triples are respectively (333,70,109) and (333,70,288); both have labels (378,378,266). All possible residues m modulo 409 satisfying the first two labels are exactly 188,189,331, whose third labels are respectively 378,66,408. None is 266. Hence no common center residue exists and both final masks are impossible.

It follows that there is **no positive center M≥2 distinct from N** with the same three ordered supports, at any height. Every actual partner would have passed the primary congruences, the pairwise-power restriction and every local unit/valuation test at every degree. No Thue or PARI calls on the previously difficult 187-equation cover are necessary for this individual closure.

## 4. Verification

The exact Python implementation verifies the input factorizations and primes, computes projected kernels with the previous checked modular diagonals, and checks the fast local bucket calculation against the direct local bitset method. Synthetic fiber tests compare the condensed records with explicit enumeration. A separately implemented JS/BigInt computation reproduced the projection sizes, the complete sequence of degree-8 counts, and the final two masks and labels.

Fiber.lean checks nested projection, parent-fiber intersection soundness, the elementary unit-character implication, the concrete final label computations, and the final finite residue contradiction at 409. It does not re-formalize the prior external Størmer uniqueness theorem or the full arbitrary-dimension matrix algorithm.

This is a particularly useful proof-of-method example because the earlier degree-3 Thue approach left thousands of candidate mask edges with expensive equations. It does not prove that degree 8, or any finite higher degree, suffices on every unknown support.


### Reproduced final result

[CI 53329926640](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53329926640) passed 504 independent fast valuation/unit bucket audits and 450 brute-force fiber-join audits. It reproduced every degree-4 and degree-8 reduction above, both last masks, and the empty final fiber. All five named Lean theorems use only standard axioms (or none); in particular `no_common_409` was verified by kernel `decide`, with no `sorryAx` or `trustCompiler`. The external Størmer support theorem remains the explicitly cited input.

The Python verification of the full 35.8-million-lift **represented** search ran in a few seconds on the CI runner because it did not materialize the Cartesian product. This is a measurement on this input, not a general complexity claim.
