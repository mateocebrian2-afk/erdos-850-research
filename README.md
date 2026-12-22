# Research on Erdős problem 850

**Global squarefree-product obstruction and 14-million smaller-start extension (22 December 2026).** Put D(t)=sf(t(t+1)(t+2)), the product of primes of odd valuation in the triple product. Every solution must satisfy **D(x)>5,000,000 and D(y)>5,000,000**; both parameters are composite, distinct congruent numbers. Using Bennett's published Pell-quartic theorem, we enumerate every positive start with D<=5M without a height bound, 1,238 starts across 1,221 distinct D, and exclude all of them as anchors in either direction. The greatest enumerated start is 2,239,277,040. This result is independent of the prior smaller-start cutoff. All 13 residual squarefree triples of the previous control have exactly one positive start. Adding the new partner-squarefree test before the simultaneous sieve eliminates the full interval 13,000,001–14,000,000 without any final Pell tests, yielding **x>14,000,000** when combined with the preceding theorem. See [QUARTIC_SQUAREFREE_BOUND.md](QUARTIC_SQUAREFREE_BOUND.md), [complete parameter log](quartic_5m.log), [anchor check](quartic_anchor_5m.log), [extension log](quartic_extension.log) and [independent audit](quartic_audit.py). Adversarial AI review passed; external review, priority and the unrestricted problem remain open.

**Full three-coordinate simultaneous-prime theorem (22 December 2026).** The new multi-prime linkage, developed from Luis Cebrian Fraile's exact-residue and single-linked-exponent contributions, independently recomputes 10,000,001–12,000,000 using the stronger method and excludes all starts from 12,000,001–13,000,000. Combined with the preceding 10-million theorem, **x > 13,000,000** with no upper bound on y. The controlled sample leaves 43 of the 213 candidates surviving single-prime linkage; an explicit three-prime witness passes every pair of its three constraints but fails their simultaneous test. See [MULTI_LINKED_SIEVE.md](MULTI_LINKED_SIEVE.md), [new interval](multi_extension.log), [reverification](multi_reverify.log), and [audit](multi_linked_audit.py). Adversarial AI review passed; external human review and priority pending. The 12-million contributed result below is historically superseded by this reverification.

**Odd gap-two extension (22 December 2026).** Adapting Luis Cebrian Fraile's exact-residue and linked-exponent contributions, and coupling two external prime constraints on the same exponent vectors, we extend the odd gap-two bound to **x > 5,500,000** with no upper bound on y and no middle-coordinate equality. On 50,000 odd starts the two-prime coupling removes an additional 1,020 of 9,457 surviving candidates. See [ODD_LINKED_SIEVE.md](ODD_LINKED_SIEVE.md), [complete extension log](linked_odd_extension.log) and [reproduction](run_odd_linked.sh). Independent adversarial AI review passed. This is a separate relaxation from Luis's full-problem extension below.

**Odd gap-two theorem (22 December 2026).** Even without the middle-coordinate match, an odd pair requires x > 5,000,000 and y−x divisible by 8 lcm(3, rad(x(x+2))). If both endpoint quotients are integers, their multiplier j=(y−x)/(x(x+2)) exceeds 5,000, is divisible by 8, and each of 2j−1 and 2j+1 has at least two distinct prime divisors. See [ODD_ENDPOINTS.md](ODD_ENDPOINTS.md), [complete log](odd_results.log) and [reproduction script](run_odd.sh). No upper bound on y; no full exclusion of odd starts. Adversarial AI review passed; external review and priority pending.

**Contributed smaller-start extension (21 December 2026; pending review).** The new exact support-residue and linked-exponent sieves, combined with the existing Pell verifier, exclude the contiguous interval 10,000,001–12,000,000 without bounding the partner. Together with the existing smaller-start theorem below, the proposed bound becomes **x > 12,000,000**. See [exact residue proof and logs](SUPPORT_RESIDUE_SIEVE.md) and [linked exponent proof and logs](LINKED_EXPONENT_SIEVE.md). On the 100,000-start comparison, the exact residue sieve reduces 4,687 unresolved starts to 1,799; the existing lifted support criterion and extra unlinked primes reduce this to 505, and the new linkage reduces it to 186. The interval computations report zero unresolved; independent full reruns, human mathematical review and application-specific priority assessment remain pending. Research contribution prepared with ChatGPT at the request of Luis Cebrian Fraile; the earlier rank and Pell methods are credited to this project. The general problem remains open.

**Pair radicals and reduced differences.** Each of the three pair products must have radical above 2,000,000. The least common multiple of the three coordinate radicals must exceed 2,000,000,000. See [the theorem](PAIR_RADICAL_BOUND.md), [enumerator](pair_radicals.py) and [list of all repeated pairs under the bound](pairs.log). This result applies without a size restriction on either start.

**Smaller-start theorem.** Every solution must have x > 10,000,000, with no bound assumed on y. See [proof and reproduction](SMALLER_START_BOUND.md), [verifier](verify_smaller.py), [complete log](verified.log) and [comparison with seven other projects](RELATED_WORK.md). The general question and external assessment remain open.

**Computer-assisted partial result (21 December 2026).** For positive integers x<y with equal radicals at three consecutive coordinates, assume x+i divides y+i for i=0,1,2. Write M=(y-x)/lcm(x,x+1,x+2). The certificate excludes every integer M from 301 through 1000. This extends the interval reported by Chowdhury (through 300) in this branch only. It is not a solution of the general open problem.

Project initiated and directed by Mateo Cebrian Fraile; mathematical research, implementation and first adversarial review were performed using ChatGPT and an AI subagent. No human peer review or acceptance by the catalog is claimed.

## New analytic result (21 December 2026)

For every coordinatewise-divisible solution, **omega(g+2M) >= 3**, where g=gcd(x,x+2) and omega counts distinct prime factors. This rules out the entire two-prime case without bounding M, extending Chowdhury's earlier one-prime exclusion and two-prime shape reduction. See [TWO_PRIME_THEOREM.md](TWO_PRIME_THEOREM.md) for the self-contained proof. AI adversarial review found no unresolved objections and supplied a simplification; external review is pending. The general problem remains open. The optional `two_prime_experiment.py` gives illustrative counts only and is not part of the proof.

## Simultaneous-square obstruction (21 December 2026)

**Historical result, superseded by the Pell square-class obstruction below.** If both endpoint quotients are squares, then **omega(M) >= 3** and **rad(c0 c2) < N/8** for N=1+2M/g. The newer result shows the hypothesis itself is impossible. See [SQUARE_ENDPOINT_THEOREM.md](SQUARE_ENDPOINT_THEOREM.md). [square_pattern_experiment.py](square_pattern_experiment.py) illustrates the criterion on finite ranges; the proof does not depend on computation. Adversarial AI review passed; human review pending.

## Review and reproduction

Python 3.8+; only the standard library is required. From this directory, without Python's optimization flag:

```sh
python3 verify.py
python3 adversarial_verify.py
```

These verifiers independently enumerate the support patterns and validate the supplied exact certificates. The second was written by the adversarial subagent. No external downloads are needed. See PROOF.md for the argument and RESEARCH.md for literature, scope, failed approaches and next steps.

The search scripts provide reproducible discovery steps: run `bash rebuild.sh` (which can take several minutes). The certified result rests on the included certificates and exact checks rather than on the search code or heuristic evidence. The rebuild wrapper assembles the search stages; the delivered certificate was checked directly by both verifiers.

## Files
- PROOF.md: proof and limitations.
- RESEARCH.md: research log.
- certificates.jsonl: one row for each of the 1,400 parameter pairs.
- verify.py, adversarial_verify.py: exact checking code.
- verification.log, adversarial_verification.log: checked outputs.
- search.py, partition.py, valuation.py, strengthen.py, kernel.py, finalize.py, composite.py, rebuild.sh: search and generation.


## Two-divisibility prime-power obstruction (21 December 2026)
For any two divisible coordinates i,j, define k=(y-x)/lcm(x+i,x+j). Then **omega(k)>=2**. The new adjacent-coordinate case does not require the third coordinate to divide and is proved using elementary valuations, congruences, LTE, and exact small cases. The nonadjacent case follows from earlier known reductions and is also proved independently in this write-up. See [TWO_DIVISIBILITY_THEOREM.md](TWO_DIVISIBILITY_THEOREM.md) and [two_divisibility_experiment.py](two_divisibility_experiment.py). Adversarial AI review passed; external review and novelty confirmation pending.


## Even two-prime multipliers (21 December 2026)
For any two divisible coordinates, k=(y-x)/lcm(x+i,x+j) cannot be **2p or 2p^2 for an odd prime p**. The theorem also gives necessary restrictions on the surviving configurations with k=2p^a, including p^(d-a)<=12p^a+1 for the genuinely nondivisible adjacent case. See [EVEN_TWO_PRIME_MULTIPLIERS.md](EVEN_TWO_PRIME_MULTIPLIERS.md) and [even_two_prime_check.py](even_two_prime_check.py). Adversarial AI review passed; external review and novelty confirmation pending.

## Unconditional Pell square-class obstruction (21 December 2026)
For any 2<=m<n, if (m²-1)(n²-1) is a square then rad(n) does not divide rad(m). Applying this to m=x+1,n=y+1 excludes every #850 pair with x(x+2)y(y+2) square, without requiring any coordinatewise divisibility. In particular both endpoint quotients cannot be rational squares. This supersedes HSFEDJ. For fixed center radical R_C and combined endpoint radical R_E, there are at most 2^omega(R_E)-1 possible centers, improved to 2^(omega(R_E)-1) for even centers when there are any. See [PELL_SQUARECLASS_THEOREM.md](PELL_SQUARECLASS_THEOREM.md) and [pell_squareclass_check.py](pell_squareclass_check.py). The underlying Pell separation is a classical consequence of primitive-divisor theory; the manuscript credits Faye–Luca and Carmichael and gives an elementary proof. Application-specific novelty has not been established externally. The complete manuscript and counting corollary passed adversarial AI review. The general problem remains open.

## Pairwise support-rank criterion (21 December 2026)
Using Størmer's classical theorem (1897), the squarefree parts of all three pairwise products must change between distinct starts with the same three supports. Thus the individual rational-quotient squareclasses are pairwise distinct. Combined with affine Legendre systems and stronger 2-primary exponent congruences, we bound the number of positive starts realizing prescribed supports by 2^min(d_01,d_02,d_12), where d_ij is the appropriate image-space dimension. Dimension zero certifies global uniqueness. See [PAIRWISE_SUPPORT_RANK.md](PAIRWISE_SUPPORT_RANK.md), [legendre_rank_check.py](legendre_rank_check.py) and [legendre_rank_check.log](legendre_rank_check.log). On 100,000 tested starts, the lifted criterion certifies 88,196 unique support patterns, including 65,911 of 72,189 starts with >=2 distinct primes in each coordinate. This is not a global height bound. The classical Størmer separation and generic sieve machinery are credited; novelty of their application-specific synthesis is pending external confirmation. Adversarial AI review passed. The general question is open.
