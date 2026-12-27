# Research log: Erdős problem 850
Date: 2026-12-21 (status updated 2026-12-24)

## Status (24 December 2026)
**Open: whether any pair exists.** What is known, by kind:
- **Effective finiteness for all pairs.** Every pair has $y+1<2^{2^{2^{102}+1}}$ ([EFFECTIVE_FINITENESS.md](EFFECTIVE_FINITENESS.md), with a compiled Lean bridge). This depends on the Lean-checked abc of Alpöge, an anonymous collaborator and Claude, not yet refereed. Smaller effective bounds hold in sub-families. All are proposed and pending review, except where marked: the two-prime loss case ([FINITE_LOSS.md](FINITE_LOSS.md), [SHORT_RUNGE.md](SHORT_RUNGE.md)); odd centers of multiplicative rank two ([CENTER_RANK_TWO.md](CENTER_RANK_TWO.md)); any fixed set of primes whose exponents change ([CHANGING_PRIMES.md](CHANGING_PRIMES.md), reviewed 24 December, twenty-first step). None of these bounds is within reach of computation.
- **Nonexistence, unconditional.** No pair with $y\le4\cdot10^{18}$ ([PARTNER_HEIGHT_1E18.md](PARTNER_HEIGHT_1E18.md), 27 December). No pair with smaller start $x\le1.4\cdot10^8$, whatever the partner. The README lists the branch exclusions: coordinatewise-divisible multipliers $M\le1000$; $\omega(g+2M)\ge3$; prime-power coordinates; and others. These are the only statements that no pair exists in a region. Separately, at every height, the set $S$ of primes whose exponents change satisfies $|S|\ge3$, $\max S\ge29$ ([LARGEST_CHANGES.md](LARGEST_CHANGES.md)) and $\prod_{p\in S}p>10^6$ ([CHANGING_SIEVE.md](CHANGING_SIEVE.md), [PRODUCT_CHANGES.md](PRODUCT_CHANGES.md)). If $|S|=3$ then $\max S>10^5$ ([THREE_CHANGES.md](THREE_CHANGES.md)), and if $|S|=4$ then $\max S>1000$ ([FOUR_CHANGES.md](FOUR_CHANGES.md), partly through the start bound).
- **Nonexistence, conditional.** All pairs, under Baker's explicit abc (Shorey–Tijdeman) or under $c<\operatorname{rad}(abc)^2$ ([ABC_CONDITIONAL_ANALYSIS.md](ABC_CONDITIONAL_ANALYSIS.md)). Odd endpoint multipliers on exactly two primes, under Ju's unestablished cubic inequality ([CUBIC_QUOTIENTS.md](CUBIC_QUOTIENTS.md) with PR 25).
- **Asymptotic.** The density theorems ([DENSITY_THEOREM.md](DENSITY_THEOREM.md) and successors) are superseded by finiteness. They remain the only global results that do not depend on the new abc proofs.

External review and priority assessment are pending throughout. [RELATED_WORK.md](RELATED_WORK.md) lists outside work and inputs.

## Selection and literature
The catalogs consulted were https://erdosproblemaday.com/ and https://github.com/teorth/erdosproblems. Several candidate problems were deprioritized because of recent claimed or established results (including 506, 993, 617, 647 and 677); no claim is made here about their final status. Problem 850 was chosen because of a specific extendable computational theorem and transparent exact certificates.

- Problem statement: https://www.erdosproblems.com/850 ; asks whether positive x<y exist with rad(x+i)=rad(y+i) for i=0,1,2.
- Christian Hercher, arXiv:2506.01099, https://arxiv.org/abs/2506.01099 : computational exclusion below y=1.4×10^12.
- Saajid Chowdhury, https://github.com/saajidchowdhury/erdos-850 and https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex : larger computational bounds, theoretical restrictions including multiplicatively dependent cases, and coordinatewise-divisible multiplier exclusion through M=300. The latter is the baseline; this project independently checks M=301..1000. No result from that repository is claimed as new.
- The literature and web search did not identify an existing result covering this new interval, but cannot establish absolute priority.

## Attempts and turning points
1. Tried multiplicative dependence and primitive-divisor/Zsigmondy arguments. The resulting restriction overlaps Chowdhury's prior theorem, so abandoned as an originality claim.
2. Applied support decompositions using the radical equality and coordinatewise divisibility. Simple congruences leave survivors; these alone are insufficient.
3. Used valuation of the middle-coordinate quotient to require an even valuation and a quadratic residue witness. Enumerated all nonempty disjoint supports.
4. Tested modular unit groups, then conditioned the prime-power exponents on the quotient being 1 modulo M, using relation kernels; an independent direct-product BFS checks the residues.
5. Remaining singleton endpoint cases with common order divisor at least 3 were excluded by a perfect-power gap and an exact upper/lower comparison.
6. Initial interval M=301..826 verified. The expansion to M=1000 initially left six patterns at M=827 and M=857. Composite moduli 791, 553, 1037 using simultaneous unit groups ruled these out.

## Result
No coordinatewise-divisible solutions with M=301..1000. Combined with the earlier reported M<=300 exclusion, the branch has a bound M>1000 conditional on accepting that earlier result. Our proof does not depend on the earlier computation for the new interval and gives no new global bound on y.

All 1,400 (M,g) pairs and 2,988 patterns checked. Categories: valuation 1776, simple congruence 728, order 370, kernel 96, power-gap 12, composite 6. Both independent exact verifiers returned no unresolved patterns. Adversarial reviewer checked support coverage, valuation obstruction, all modular conditions and the singleton perfect-power inequality; initially verified through 826, then independently through 1000. No open objections from AI review; human review remains required.

## Second result: analytic two-prime obstruction (21 December 2026)
We proved omega(g+2M)>=3 for every coordinatewise-divisible solution (no bound on M). An initial congruence argument handled non-3-power larger prime powers; the dominant 3-power case used a fourth-power gap and an exact classification of order three. The adversarial AI reviewer checked both arguments and suggested that the order-three classification and fourth-power gap also subsume the non-3-power congruences, yielding the shorter final proof. All cases checked; no unresolved objections from AI review. The previous Chowdhury write-up contains the two-prime shape reduction but we found no uniform exclusion in the checked sections or literature search. Human review and absolute priority remain open.

See TWO_PRIME_THEOREM.md. The optional illustrative experiment counts parameter pairs with two endpoint prime factors for 1001<=M<=100000: 42,492 for g=1 and 20,741 for g=2; of these, 4,600 and 932 respectively satisfy the earlier middle valuation/QR necessary condition alone. These counts do not measure novelty relative to every previous restriction and are not part of the proof. A Dirichlet progression provides infinitely many g=1 examples passing that middle condition.

## Third result: simultaneous-square obstruction (21 December 2026)
We investigated the three-prime endpoint case. There is no automatic common exponent when a support contains two primes, so the earlier fourth-power gap cannot be applied uniformly. Instead, assuming both endpoint quotients are squares, the exact difference-of-squares identity yields strict bounds m²<h/4 for integral h or m²<h/2 for nonintegral h (h=M/g), after excluding differences 1 and 2. Hence rad(c0 c2)<N/8 (N=1+2h). Using square roots of unity modulo full prime-power components of M (and the stronger modulus M*m), we then prove omega(M)>=3; the AI adversarial reviewer checked the identity, all odd/even cases, and small exceptions, independently deriving the odd-M strengthening. See SQUARE_ENDPOINT_THEOREM.md. No corresponding theorem was located in the previous write-up reviewed. This does not resolve the entire three-prime case.

The illustrative square_pattern_experiment.py counts 3,153 parameter pairs and 11,422 ordered singleton endpoint-prime-pair choices for 1001<=M<=100000 with omega(M)<=2, omega(E)=3, an eligible middle witness disjoint from the endpoints, and even multiplicative orders of both endpoint primes modulo M. These are excluded by the new square theorem; some may already fail other necessary conditions. It is not a classification of all candidates in the interval.

An exploratory run of the existing valuation/congruence search on 1001<=M<=5000 restricted to omega(E)=3 was started but stopped before complete stronger certificate checking. No new complete finite exclusion is claimed. The next step is to integrate the square-endpoint test directly into the certificate engine, refine exponent-parity filters for two-element support, and pursue residual patterns with one nonsquare endpoint. In parallel, consider non-coordinatewise-divisible cases using reduced numerator/denominator quotients.

## Publication status
Public repository: https://github.com/mateocebrian2-afk/erdos-850-research . All 16 published files were checked against their local Git blob hashes. The proof and certificate were submitted using immutable commit `dd7efab957e50fb8a85b7c67a5b3277d2cc19d45` on 2026-12-21 to Erdős Problem a Day, as a partial result. The site confirmed receipt and placed it in the review queue (submission reference TGD4HR). No acceptance or external mathematical verdict has been issued. If published by the catalog, the submission page will be https://erdosproblemaday.com/submission/tgd4hr .

The second analytic theorem was submitted on 2026-12-21 as a distinct follow-up partial result, linked to immutable commit `bdf9e8b407dd685497d0d0a1847e45fc4e3a4f07`. Receipt: 2YUMTT, review pending. If published by the catalog, it will appear at https://erdosproblemaday.com/submission/2yumtt . No external verdict or acceptance has been received.


### External submission receipt
- 2026-12-21: submitted the simultaneous-square theorem as a distinct partial result to Erdős Problem a Day using immutable proof commit `33b424b086b2cbf700b4dea6bd0cb826a9c777`. Receipt **HSFEDJ**; site confirmed the result is in the queue, with verdict usually within a few days. If published: https://erdosproblemaday.com/submission/hsfedj . No verdict, acceptance, novelty confirmation or reward yet.


## Fourth result: obstruction with two divisible coordinates (21 December 2026)
For any two divisible coordinates i,j define k=(y-x)/lcm(x+i,x+j). We prove omega(k)>=2. The nonadjacent conclusion is implicit in prior Chowdhury reductions, but the adjacent restriction is new to the literature checked, and requires no divisibility at the third coordinate. Starting from rad(z)=rad(Y) and Y=z+k(z+e)(z+2e), with z the other coordinate, a prime-power k and a lower coordinate with at least two distinct prime factors force k=p^a for odd p, z=2^c k, Y=2p^b. Valuations, parity, and a 2-adic LTE inequality give only k=3,5,9; all are eliminated exactly. The reviewer independently checked the argument and supplied an elementary proof for single-prime coordinates and the nonadjacent case, removing any need to appeal to Chowdhury's Zsigmondy reduction. See TWO_DIVISIBILITY_THEOREM.md. The optional experiment tests 9,684 odd prime powers k<=100000 at 2<=c<=60 (166 eligible pairs, 332 signed tests, zero hits); six exact final proof rows are separately reproduced. External review and novelty confirmation remain pending.

A genuine barrier to extending the relaxed lemma: k=46, z=92, e=-1 yields Y=376832=2^14*23 with equal radicals 46. All three lower coordinates 90,91,92 have at least two primes, but the full triple fails at 91 (376831=91*41*101). Thus an extension to k with two distinct prime factors must use at least one of the other radical conditions. Next: study k=2^r p^a or pairs with fewer than two divisible coordinates, explicitly using the additional radical equalities. A newly dated height-threshold preprint https://hexagonmath.org/pdf/2612.05329v1 was identified; it reports a threshold using a stated fixed-parameter length comparison, not a resolution of #850. We have not independently verified that comparison or used the preprint in the proof.

### Fourth submission receipt
- 2026-12-21: sent the two-divisibility prime-power obstruction as a distinct partial result to Erdős Problem a Day using immutable proof commit `f0c1bf57cbf9451ae01441445cf5bf6ebd053cb3`. Receipt **3RP7Q5**; site confirmed the result is in the queue. If published: https://erdosproblemaday.com/submission/3rp7q5 . No external verdict or novelty confirmation yet.


## Fifth result: two-prime multipliers 2p and 2p^2 (21 December 2026)
We proved a uniform theorem excluding k=2p and k=2p^2 for every odd prime p and every pair of divisible coordinates i,j, k=(y-x)/lcm(x+i,x+j). This is a new extension of the prime-power obstruction. For adjacent pairs with k=2p^a, the valuation at 2 first gives impossibility of c=1 and c>=3 for the missing lower coordinate z=2^c p^d. The latter uses parity, LTE and a monotone exponential inequality that leaves only 14 signed exact candidates (all excluded). The critical c=2 case yields d≠a,2a,3a, and if d>a then p^(d-a)<=12p^a+1 from consecutive twice-square gaps and square roots of unity modulo p^(d-a). A few additional gcd obstructions from BOTH included coordinate quotients and exact final tests eliminate all remaining a=1,2. If d<a both adjacent and missing coordinates divide. For nonadjacent pairs, k=2p^a forces m=2p^d with d<a, all three coordinates divisible, p=5 mod8, h=a-d odd and 3h<=2d+1. The last condition was derived by the independent AI reviewer and strengthened/checked in collaboration. Exact tests and congruences exclude the nonadjacent cases a=1,2. The proof includes an elementary appendix removing dependency on the prior no-prime-power coordinate theorem; the p=5 exception in that appendix was independently corrected. All 34 explicit signed or remaining numerical tests pass; no unresolved objections from adversarial AI review. External review and novelty remain pending.

See EVEN_TWO_PRIME_MULTIPLIERS.md and even_two_prime_check.py / .log. This is not a classification of all k=2p^a or all two-prime multipliers. With exactly two divisible coordinates and k=2p^a, only adjacent cases with d>a survive, subject to d≠2a,3a and p^(d-a)<=12p^a+1. Next: exploit both quotient-support gcds for remaining exponent pairs, consider k with two odd prime factors and nondivisible triples; a major blocker is that the remaining-coordinate radical condition alone admits examples and the two independent prime exponents can vary. The earlier finite M interval and square-endpoint results remain separate.

### Fifth submission receipt
- 2026-12-21: sent the even two-prime multiplier theorem (2p and 2p^2 plus uniform 2p^a restrictions) as a distinct partial result to Erdős Problem a Day using immutable proof commit `1abb02a87390f826f81d6d80ba5035b0d9b4d238`. Receipt **5PNZ6P**; site confirmed the result is in the queue. If published: https://erdosproblemaday.com/submission/5pnz6p . External verdict and novelty confirmation pending.

## Sixth result: unconditional Pell square-class obstruction (21 December 2026)
The odd semiprime multiplier line k=pq stalled: if the nondividing coordinate has both p and q, one exponent may rise and the other fall, leaving independent exponential Diophantine equations; no full exclusion was obtained. We changed strategy to a necessary condition using only the middle radical. If (m²-1)(n²-1) is square for 2<=m<n, the centers lie in the same Pell sequence. An elementary Euclidean descent on indices gives gcd(X_r,X_s) in {1,X_gcd(r,s)}. If the larger coordinate has all its prime factors in the smaller, the larger is an odd-index Chebyshev composition relative to the gcd coordinate W. Its quotient by W must divide the index k by exact prime valuations, but T_k(W)/W>=W^(k-1)>k. All steps are proved in PELL_SQUARECLASS_THEOREM.md. This gives the unconditional #850 necessary condition sf(x(x+2)) != sf(y(y+2)), and rules out simultaneously rational-square endpoint quotients. It subsumes the third (HSFEDJ) result; its older conditional bounds are now vacuous under the full #850 hypotheses and are preserved only as history.

The theorem gives a fixed-support counting bound: at most 2^omega(R_E)-1 centers for given middle radical R_C and combined endpoint radical R_E, at most 2^(omega(R_E)-1) for even centers with any solutions. Two adversarial checks of the general proof and complete manuscript including the count found no unresolved mathematical objections. Finite exact checks: 121,275 index pairs, 8,721 prime valuations, all passed. These checks are independent of the analytic argument and illustrative only.

Priority: the reviewer identified Faye & Luca, arXiv:1605.03756v2 (2017), section 2, pp. 2–3, using Carmichael's primitive-divisor theorem to separate prime supports of distinct odd-index Pell X coordinates. The general noninclusion theorem is classical in substance, not claimed new. The elementary proof and #850 application/counting bound are documented; application-specific novelty is not guaranteed. Checked the prior #850 paper and searches without finding this application. No human peer review or external novelty confirmation yet. Next concrete step: use the distinct endpoint square classes as an exponent-parity constraint in support decomposition, and determine whether any forced parity relation can handle nonsquare endpoint quotients; alternatively investigate Pell Y-coordinate support restrictions and possible extensions to neighboring Pell parameters. The theorem supplies no global height bound or resolution of the remaining square classes.

### Sixth submission receipt
- 2026-12-21: submitted the stronger Pell square-class obstruction and fixed-support counting bound as a partial result explicitly superseding HSFEDJ, using immutable commit `a791fd20a5bdc543169876503dacdbc922e11489`. Receipt **4H3KQS**. The site confirmed the result is in its review queue and that a confirmation email is on its way. If published: https://erdosproblemaday.com/submission/4h3kqs . No external verdict or novelty confirmation yet. Classical Pell antecedents and AI contributions were disclosed in the submission.

## Seventh result: fixed-support pairwise rank criterion (21 December 2026)
Turning point: prime-exponent parity is constrained by cross-coordinate Legendre symbols. For each coordinate i, the squarefree exponent vector satisfies an affine linear system with rows indexed by odd primes q in the other two coordinates. The difference vectors lie in the kernels. The reviewer gave two additional mod8 relations for odd starts. Independently deriving a Pell Y-coordinate separation led to an exact classical antecedent identified by the reviewer: Størmer (1897), Klazar's 2010 expository note Theorem 2, https://kam.mff.cuni.cz/~klazar/stormer.pdf. Applying Størmer to d formed from the larger m²−1 by retaining exponents 1/2 yields directional radical noninclusion for equal squarefree parts. It implies all three pair-product squareclass maps are injective on the set of starts with the fixed support triple, not only the endpoint pair as in the sixth result. No novelty is claimed for this classical lemma. Zhang (2026), Equal radicals of consecutive products, Lemma 2.1, also uses the classical Pell embedding. The specific rank criterion is our proposed problem-specific synthesis, not a novelty claim for modular sieving.

For H the joint kernel (with the mod8 constraints when applicable), the dimension of each pair projection is d_ij. The number of starts realizing the supports is at most 2^min(d_01,d_02,d_12); dimension zero gives global uniqueness. Strengthened the Legendre systems using full 2-primary discrete log rows modulo 2^k, with exact modulo-power pivot elimination to get the parity image. The mixed-modulus projection proof and all pairwise arguments passed independent adversarial review. The reviewer independently exhaustively checked 1,500 small mixed-modulus matrices and 2-primary logs for odd primes <300, in addition to the project's 400 small brute tests, 121,275 Pell index pairs and 100,000 realized support patterns. Endpoint-only Legendre certifies 49,491 starts; three pair projections certify 75,764; lifted criterion certifies 88,196, including 65,911 of the 72,189 starts having at least two distinct primes in each coordinate. It reduces min dimension for 13,992 starts; the extra mod8 relation alone improves min dimension for zero starts in this sample. The counts measure the criterion only, do not imply a global height bound or fraction of the infinite problem; earlier exclusions may overlap. The examples x=114 and x=10^14 certify uniqueness globally; the latter's factors and primality checked by trial division. See PAIRWISE_SUPPORT_RANK.md and legendre_rank_check.py / .log. No external acceptance yet.

Blocker: positive-dimensional images remain (11,804 starts in the sample); no argument forces all possible support triples into dimension zero. Next: use valuations at 2 more fully for even starts, add congruences modulo prime powers when exponents are known, or impose the pairwise distinct squareclass condition directly as a joint nonzero-projection sieve. Continue exploring positive-dimensional families and link the criterion with the earlier coordinatewise-divisible multiplier certificate search. The earlier conditional square endpoint result remains superseded. The squareclass technique's classical Størmer antecedent is disclosed here and in the new manuscript.

### Seventh submission receipt
- 2026-12-21: submitted the fixed-support pairwise rank criterion and 2-primary lifted sieve, immutable commit `6ad600a184bd7e7a6fac508462632c986c982a33`, to Erdős Problem a Day as a partial result. Receipt **7QE6ZS**; site confirmed the result is in the queue and a confirmation email is on its way. If published: https://erdosproblemaday.com/submission/7qe6zs . Clearly credited Størmer's classical theorem, generic modular sieve techniques and AI authorship; asked for application-specific novelty review. External verdict and acceptance pending.

## Eighth result, 21 December 2026

See SMALLER_START_BOUND.md and RELATED_WORK.md. The latter pins seven GitHub projects, including the prime-power exclusion from OMEGA-850, the finite-height computations of Wang and Chowdhury, and a counterexample to an endpoint-only inference. We use no previous numerical bound. The positive-dimensional cases left by the seventh test suggested enumerating all distinct parity differences and exploiting Størmer on every pair. Direct continued fractions for the larger coefficient left 1,629 of the first 100,000 undecided at a 2,000-step limit. Working first with the squarefree coefficient and lifting by the exact least Pell index proved more effective.

The first complete pass with 100,000 steps per continued fraction left x = 5,052,646 and 5,683,064 undecided. Both fail the prime support test on the fundamental coefficient with a larger budget. A fresh complete pass with a final 500,000-step fallback covered 100 consecutive blocks of 100,000 starts, with 1,149,856 parity triples tested and zero unresolved. The reviewer checked the arguments, code, totals and contiguous log, reran crosscheck.py and carried out independent tests. The auxiliary tests alone do not prove the theorem.

Next step. Replace the smaller-start limit by a bound on the radical of a pair product. For a reduced coordinate ratio a/b, odd primes of the complementary two positions must divide a-b. Enumerate the Pell centers with small radical and examine every pair with identical ordered supports.

## Ninth result, 21 December 2026

We considered increasing the x threshold, returning to two divisible coordinates, and bounding reduced coordinate differences. We chose the last route because it works with nonintegral ratios too. For (y+i)/(x+i)=a/b in lowest terms, the other positions force their combined radical to divide rad(2(a-b)). This changes the search space from starts to Pell coefficients. Directly constructing the lifted Pell solution can require very large integers. Computing only the prime valuations on the required support suffices to reconstruct every admissible center. The direct computation on the smaller range remains as a check.

See PAIR_RADICAL_BOUND.md, pair_radicals.py and pairs.log. With R at most 100,000 the pilot found 1,499 centers and 27 matching pairs. The full bound R at most 2,000,000 gives 7,159 centers, 33 matches and 43 failed extensions. The test in check_pairs.py agrees with direct continued fractions for 2,217 coefficients at R at most 1,000. The full calculation implies rad(a-b) > 1,000,000 at all three positions and lcm(rad(x),rad(x+1),rad(x+2)) > 2,000,000,000. Compare the elementary lower bound 2,310 in the abstract of [Chowdhury](https://github.com/saajidchowdhury/erdos-850/blob/6a8d9b11e92fa9b4fd4666a0f19117096a27a1bf/paper.tex). This compares explicit statements and does not claim a literature record. Neither finite enumeration relies on the other numerical result.

Blocker and next step. Increasing N alone leaves all larger radicals open. For a structural advance, group each pair by its two ordered supports and study when two different squarefree parts can give the same ordered split. First classify the repeats in pairs.log by whether both starts are even and whether their ratio is a square. Seek an obstruction in the cases with an odd endpoint by combining the pair congruences with the missing coordinate. The famous two-term examples and (4,16) show why endpoint matching alone cannot finish the argument.

Adversarial AI review of the ninth manuscript, enumeration and corollaries found no outstanding objection. The reviewer independently checked the count of squarefree D by Möbius inversion and factored the 33 repeats and their 43 extensions. The smaller comparison also passed. Human review and priority confirmation remain pending.

The first classification of pairs.log gives all 23 gap-two matches with even starts. Ten have square first ratio, four have square second ratio and nine have neither. Nine of ten adjacent matches have even starts. The odd adjacent example is (75,1215). To reproduce, for each record with starts z,s and gap g, test whether z*s and (z+g)*(s+g) are perfect squares with integer square roots. The next open target is a structural restriction on odd gap-two matches above the radical bound. This observed pattern supplies no proof beyond the enumerated range.

### Combined submission receipt, 21 December 2026

Erdős Problem a Day acknowledged receipt **69gwfg** for the two computer-assisted partial results at commit [c5d2bcc](https://github.com/mateocebrian2-afk/erdos-850-research/tree/c5d2bcc82bff660430d83e46fa527ba665357d10). This submission includes the smaller-start theorem, pair-radical theorem, comparison and full code. The site confirmed the submission is queued for an email-only verdict. The manuscripts and code are public on GitHub. No acceptance, independent human review or claim of priority is implied.


## Contributed support-residue and linked-exponent sieves, 21 December 2026

Luis Cebrian Fraile requested a contribution to Mateo's project, prepared with ChatGPT against commit `7a5a31b31ad1af5149bcad0298321f390c992960`. The unmodified upstream verifier and rank routines remain dependencies. The exact support-residue sieve computes all parity-constrained powers of each permitted prime modulo a modulus by terminating on its first repeated residue, then multiplies the resulting sets. It uses both prime powers and composite moduli; the comparison with arbitrary-square residues on exactly the same moduli is in `support_residue_comparison.log`. On 100,000 starts, candidates drop from 7,815 to 2,385 and unresolved starts from 4,687 to 1,799. The new interval 10,000,001–11,000,000 was checked in ten contiguous blocks without a partner-height cutoff, with zero unresolved. The earlier theorem through ten million is needed only for a combined bound. See SUPPORT_RESIDUE_SIEVE.md and its exact reproduction commands.

Follow-up: the existing 2-primary lifted support criterion is recovered as an affine congruence feasibility problem for the exponent differences with prescribed parity. The new step couples that same integer exponent vector to the target residue at an external prime. On the fixed-sieve survivors, the lifted criterion leaves 617 candidate triples for 537 starts; the same additional external primes independently leave 581 triples for 505 starts, and the linked criterion leaves 213 triples for 186 starts. The linkage itself resolves 319 of the 505 starts (63.17%). The controlled comparison checks equivalence to the original lifted kernels, and the affine solver and character image were independently checked against exhaustive small enumeration. A worked example at x=798 links the support prime 5 to external prime 29; it is an elementary strict exclusion of one parity candidate that passes every unlinked modulus in the chosen list. See LINKED_EXPONENT_SIEVE.md and `linked_exponent_control.log`.

The follow-up run covers 11,000,001–12,000,000 without bounding y in ten contiguous blocks; zero unresolved. The linked stage reduces 37,826 fixed-sieve surviving triples to 3,272 requiring Pell checks. The combined proposed smaller-start bound is x>12,000,000, conditional on the correctness of these computations and upstream reductions. No independent full rerun of either million-start extension or human review is claimed; generic S-unit sieving is classical and priority of this application remains unconfirmed. No new external catalog submission has been made.

Next: link multiple external-prime constraints on the same exponent vector, explore residual patterns and adaptive primes, and independently reproduce the interval computations before public claims beyond the review branch. The odd gap-two structural question remains open.

## Tenth result: odd endpoints, completed 22 December 2026

See ODD_ENDPOINTS.md and run_odd.sh. The gap-two question is explicitly posed in section 6 of [Chowdhury's earlier note](https://github.com/saajidchowdhury/erdos-850/blob/6a8d9b11e92fa9b4fd4666a0f19117096a27a1bf/notes/2026-08-20-gap-two-pairs.md). Its finite-height search and multiplier parametrization are credited. Crossing the Jacobi symbols and swapping x,y yields agreement modulo 8, hence 8 lcm(3,R) divides the difference, R=rad(x(x+2)). The four diagonal residue cases remain possible; this alone gives no contradiction.

In the branch with both endpoint quotients integral, j=(y-x)/(x(x+2)) is divisible by 8. The order modulo j excludes prime powers 2j+1, and factoring q^t+1 excludes prime powers 2j-1. The first exponent sieve with fixed smaller moduli left cases at 512, 1024 and 4864. Higher exponent moduli 32, 256, 64 respectively close them. Exactly 336 of 625 multiples of 8 through 5,000 survive the prime-power exclusions. The final run eliminates all 6,064 nonempty support choices, without bounding the exponents. Thus j>5000 in this branch.

The full odd gap-two run examined all starts through 5,000,000 and all possible partner heights. It reduced 2,255,812 candidate records to 83,900 after exact C++ Pell filtering, then excluded 41,974 for an even index and 41,926 by nonsquare reconstruction, leaving zero. The first million pilot gave the same type of exhaustion. The direct subset checks through 20,000, 4,999 positive controls, 2,592 Python-vs-C++ comparisons and independently rerun final stage passed. Adversarial reviewers regenerated the complete candidate stream byte-for-byte (SHA-256 d5a4cd31e98df3d58a25249a4807563267189c37908524c2ed9c9eab99aa8989), checked the arguments, code, arithmetic and final log; the ten-minute C++ sweep was not independently repeated. No claim is made of human review or priority confirmation. The original three-coordinate problem has different and stronger smaller-start bounds (including Luis's contributed extension, which remains pending independent review).

Next: combine Luis's exact support-residue and linked-exponent contributions with the two-coordinate verifier. In particular evaluate the smaller set of parity candidates before expensive continued fractions. Seek structural constraints on the Pell fundamental neighbors and the ranks of apparition for odd indices.

### Odd endpoint submission receipt, 22 December 2026

Erdős Problem a Day confirmed receipt **9pag68** of the analytic congruence, the bound in the endpoint-divisible branch and the odd gap-two smaller-start theorem at [794cb51](https://github.com/mateocebrian2-afk/erdos-850-research/tree/794cb519d0faf955812a3ab5311960e3649a0719). Review queued, with verdict requested by email only. Luis's contributed twelve-million full-problem extension was not claimed in this submission. 

## Eleventh result: coupling two external primes, 22 December 2026

Built on Luis Cebrian Fraile's contributed exact support-residue and linked-exponent sieves in ae0dcc1b21991c919981b4e6f5fea8bfddb9a168, preserving those files and their attribution. Adapting to the gap-two relaxation, odd_linked.py imposes distance-two exact residue checks and affine support constraints. The novel step in this project is to couple two external primes: append both target log equations to the same exponent difference system. This is the direction explicitly proposed in Luis's linked-exponent manuscript. Generic S-unit congruence coupling is classical. Absolute priority is not claimed.

On 50,000 odd starts through 100,001, the original parity sieve provides 33,820 candidate records; after exact support residues, support-joint feasibility and single-external filters 9,457 remain. Pair-linking excludes 1,020 additional records, a 10.79% reduction, to 8,437. The direct witness x=217,F=(1,219), moduli 5 and 17, passes each separately but fails jointly. The independent reviewer reproduced the allowed log sets, checked the logs and candidate subset relation, and reran the witness check. See ODD_LINKED_SIEVE.md.

The new interval 5,000,001–5,499,999 comprises 250,000 odd starts in 50 blocks. The sieve covers all 239,409 candidates, leaving 75,161 for the exact C++ Pell stage. That stage retains 2,365, all rejected (868 even index, 1,497 nonsquare). The verifier's final line uses the combined cutoff, which relies on the earlier five-million theorem for its lower interval. The reviewer independently checked contiguous coverage, counts, candidate uniqueness and ordered subsequence, and reran the last stage with matching output. The full sieve and intermediate C++ run were not independently repeated. The combined odd gap-two bound is x>5,500,000, with no bound on y and no condition on the middle. It does not resolve the infinite remaining range.

Next concrete direction: connect this joint-prime coupling to the original three-coordinate sieve contributed by Luis. Start with a controlled comparison on the same 100,000-start sample as LINKED_EXPONENT_SIEVE.md and retain only exact exclusions. Seek a structural explanation of the residual support patterns rather than extrapolating finite evidence. Also investigate whether selecting external primes by rank of apparition rather than just small target-set size makes the odd sieve stronger.

### Linked odd endpoint supplement receipt, 22 December 2026

Erdős Problem a Day confirmed receipt **u3saer**, supplement to **9pag68**, for [commit 137ad3d](https://github.com/mateocebrian2-afk/erdos-850-research/tree/137ad3d7afcca6f97fc67d1b98f91516e25d01fb). It presents the two-external-prime coupling, controlled witness and verified odd gap-two extension. Luis Cebrian Fraile's preceding contributions are explicitly credited. Review queued, email-only verdict requested. External verdict and priority assessment are pending.

## Twelfth result: simultaneous external-prime constraints on all three positions, 22 December 2026

Built on Luis Cebrian Fraile's contribution ae0dcc1b21991c919981b4e6f5fea8bfddb9a168 and the preceding odd two-prime experiment. See MULTI_LINKED_SIEVE.md. The entire vector of exponent differences in each position is shared by the affine constraints for every chosen external prime. DFS rejects only if all branches are inconsistent; a budget exit is retained. General S-unit modular sieving is classical, including Alvarado et al., arXiv:1903.00977, section 6.2. No priority claim is made.

Controlled comparison on the same first 100,000 starts: 7,815 baseline parity candidates, 2,385 exact-residue survivors, 213 singly linked survivors, 55 after the tested pair sieve (pair target products capped at 256), and 43 after the joint sieve. Distinct starts 4,687, 1,799, 186, 51, 43. The direct witness x=5760, F=(6,5761,2), external primes 17,193,97 yields respectively 13,9,39 compatible targets for the three pairs and none for all three. The direct modular-power check does not import the discrete-log or affine solver.

New interval 12,000,001–13,000,000: 37,955 exact-residue candidates, 3,187 single-linked, 105 simultaneous survivors, all rejected by the existing Pell rank/modular test. The stronger method also reverifies Luis's 10,000,001–12,000,000 interval in 20 blocks: 74,728 exact residues, 6,543 single-linked, 215 joint survivors, all rejected by Pell. No unresolved starts or budget exits in either range. The new and repeated intervals total three million starts. Combined with the original 1–10 million theorem this proves x>13,000,000, without any partner height bound. Independent adversarial AI reviewer reran direct witness and 2,000 realized cases, checked 300 random support systems plus 137 simultaneous systems and 548 low-budget checks by exhaustive enumeration, and checked all 30 blocks and counts. The reviewer did not repeat the full interval runs. See multi_linked_audit.py. No human review or acceptance implied.

Next concrete direction: classify the residual 43 candidates by their squarefree triples. All 13 distinct patterns occur for genuine triples beginning at 3–134 (multi_survivors.py). This is an observation from the sample, not a proof of global exhaustion. One promising strategy is integral points on the curves V^2=Z^3-D^2 Z for D=sf(F_0 F_1 F_2), since a putative y produces Z=D(y+1), V=D^2 sqrt(y(y+1)(y+2)/D). Another is to generalize the simultaneous sieve to odd-primary character components. A preliminary attempt simply adding all 1 mod 4 primes through 4096 was too slow for the value gained; no conclusion drawn beyond the completed controlled experiments.

### Simultaneous-prime supplement receipt, 22 December 2026

Erdős Problem a Day confirmed receipt **Y36GP7** for [commit 3982f12](https://github.com/mateocebrian2-afk/erdos-850-research/tree/3982f1209ee2720d1e9cd7c75772e99c2956e587), supplement to 69gwfg and u3saer. The submission describes the three-prime witness, the controlled comparison, the 10–12 million reverification and the new interval through 13 million. Luis Cebrian Fraile's contributions are credited explicitly. The site confirmed an email-only review queue; no public posting consent, external verdict, priority determination or human peer review is claimed.


## Thirteenth result: global squarefree-product obstruction, 22 December 2026

See QUARTIC_SQUAREFREE_BOUND.md. The thirteen residual patterns from the preceding multi-prime sieve were realized by small positive starts; instead of assuming empirical uniqueness, reduce t+1=b u², t(t+2)=d v², with coprime squarefree b,d and d>1, to b²u⁴-dv²=1. The source is Michael A. Bennett, *Lucas' square pyramid problem revisited*, Acta Arithmetica 105 (2002), 341–347, Theorem 2.2, https://www.math.ubc.ca/~bennett/paper21.pdf . This theorem gives a finite exact list of possible first Pell components for each (b,d), including exceptional (1,1785); no numerical upper bound on t is imposed. The reduction and quartic classification are classical and credited; the new application is bidirectional exclusion of every anchor in a squarefree-product region. Luis Cebrian Fraile's preceding residue and linked-exponent contributions are credited.

We implemented the first-component ranks via orders of squared Pell units mod p and compatibility of their odd-multiple index classes. For D=bd<=100,000 there are 294 positive starts at 281 D (Bennett's original count 280 is corrected in OEIS A335785 with his agreement); for D<=1M, 688 starts at 671 D; for D<=5M, 1,238 starts at 1,221 D. The 5M run covers 3,039,632 squarefree d and 20,268,942 b>1 pairs; all tests exact. The largest anchor is 2,239,277,040, and 10 exceed 13M. Every anchor in the 5M list is excluded, 499 empty/singleton support, 701 parity unique, and 38 Pell unique (50 remaining parity candidates, all rejected); no unresolved. Factorization uses trial division and exclusions are valid for either a smaller or larger partner. Thus D(x),D(y)>5M irrespective of either height, independent of the previous smaller-start theorem. Further, both D are distinct composite congruent numbers (Bennett Corollary 2.3 and Proposition 3.1 plus pairwise Størmer parity distinction).

All 13 observed residual squarefree triples have exactly one positive start in the global classification, so the 43 sample survivors cannot be partners. This is now proved for those patterns, not for unenumerated patterns. The new partner cutoff preceded the original simultaneous sieve on 13,000,001–14,000,000; 12,486 of 121,898 baseline candidates excluded directly, 32,287 pass exact support, 3,087 pass single-link, zero pass simultaneous. No final Pell work needed. The 10-block run extends the smaller-start theorem to 14M.

Adversarial AI review confirmed exact Bennett theorem and exception, rank formulas, 50-block enumeration accounting and exact identities, independent squarefree/number-of-divisors marking, equality of earlier sublists, regenerated all 1,238 anchor checks and independently enumerated all parity subsets in 739 nonsingleton anchors. Direct controls cover 5,351 prime periods, 3,388 combined ranks, and 674 direct-scan points through 1M. New extension's 10 blocks and all counts checked. Full parameter and interval sweeps not rerun by reviewer. No human review, acceptance or priority claimed. Reproduction and logs in QUARTIC_SQUAREFREE_BOUND.md, quartic_audit.py and associated files.

Next concrete direction: exploit the quartic first-component characterization as a general candidate test even for D beyond the precomputed interval, coupling the rank conditions for *all* prime divisors of the middle coordinate with those for its parity-selected divisor b. In particular b>1 forces the same least index for b and rad(t+1), while b=1 forces one of the first two Pell components. This may give further exact filters without increasing the finite D bound. General solutions with both squarefree products >5M remain open.

### Squarefree-product supplement receipt, 22 December 2026

Erdős Problem a Day confirmed receipt **pd93h5** for [commit 7b29cbd](https://github.com/mateocebrian2-afk/erdos-850-research/tree/7b29cbd5e60e62919dd167cee7a23142377e6443), supplement to Y36GP7. Submitted the global squarefree-product obstruction D(x),D(y)>5M, composite distinct congruent-number corollaries, 13-pattern classification and smaller-start extension through 14M. The submission credits Bennett and Luis Cebrian Fraile explicitly and describes the scope of independent adversarial AI checks. The site confirmed an email-only review queue; no public posting consent, external verdict, priority determination or human peer review is claimed.


## Fourteenth result: synchronized Pell ranks and exact central reconstruction, 22 December 2026

See MIDDLE_RANK_RECONSTRUCTION.md. For d=sf(t(t+2)), R=rad(t+1), the positive Pell index k is precisely alpha_d(R), the lcm of the first-component ranks of every central prime, if their 2-adic valuations match. This reformulates our earlier elementary noninclusion argument (sixth result), not a new priority claim for (d,R) injectivity. LTE for T_{rm} at odd multiples gives v_p(T_{rm})=v_p(T_r)+v_p(m); proof via dominant linear binomial term. Indeed if k=alpha(R)m, odd m, then T_k/T_alpha divides m but is >m for m>=3, hence k=alpha(R). Classical Lucas valuations are credited (Sanna, Fibonacci Quarterly 54, 2016). Størmer's endpoint minimal index beta must equal alpha(R). Thus center exponent parity is predicted from local ranks and valuations, not a free variable. Bennett Theorem 2.2 adds coverage alpha(b)=k for b=sf(t+1)>1 and k=1 or2 if b=1 (including exception).

A global divisibility bound is k|L(R), the lcm of (p−(-1/p))/4 for odd central p; odd endpoint-even-support ranks likewise divide (q−(d/q))/2. In particular the largest central prime's valuation equals its base rank valuation. If gcd(R,L(R))=1, equal middle radicals at distinct starts force at least one base valuation >=2. Chebyshev canonical endpoint classes: for odd k, sf(T_k±1)=sf(T_1±1); for even k the ordered pair is (sf(2d),2). In fact sf(t+2)=2 iff k even.

Exact fibre reconstruction: for arbitrary (d,R) squarefree parameter and prime support, first determine k and e_p=v_p(T_{r_p})+v_p(k/r_p), reconstruct t=prod p^e−1, then check d divides t(t+2) with square quotient. If not, the fibre is empty. This decision needs neither Bennett nor Størmer and does not construct the full T_k; optional CF budget always leaves undecided. 949 independent small fibres (26 points, 923 empty), 1,238 genuine quartic anchors, all checked. This is a new algorithmic way to use the earlier uniqueness. For candidates of full #850, exact support and squarefree tests of the reconstructed center decide the partner, with equality to anchor excluded. Test x=14506960, d=13949, D=202357598989, both ranks 172702, valuations 1 and1; reconstructed partner equals anchor, and the fibre is empty by square test.

Same 100k comparison before D cutoff: 7793/7815 baseline candidates eliminated; 2381/2385 exact-support candidates, all 213 singly linked and 43 joint survivors. Residual 22 and 4 CF budgets are undecided. Prior endpoint-only modular screen passes the strict witness x=2649,F=(1,10,11), middle ranks 1,1,13 but alpha(b=10)=1 contradicts k=13; this witness is already covered by the global D bound, no claim of strict improvement over all earlier filters.

New contiguous intervals 14–15M and 15–16M: 32,342 and 32,745 fixed-sieve survivors AFTER the previous D>5M cutoff, middle stage eliminates 21,973 and 22,091; remaining 10,369 (10,368 budgets+1 possible) and 10,654 (all budgets) then reduced to zero by single/joint sieve, no final Pell work. In second interval no candidate reached reconstruction stage; strict reconstruction effect shown separately by first-interval witness. Thus x>16M, no y limit. Independent adversarial AI reviewer verified proofs, canonical identities, strict witnesses, reproduced controls and first comparison and 1,238 anchors, audited both 10-block logs. Full million-start sweeps not rerun by reviewer. No human review, acceptance, or priority claim.

Next: replace parity-triple searching by candidate endpoint-squarefree d searching for a fixed middle radical. Use exact fibre recovery (not full Pell powers), deduplicate repeated d, and derive cheap rank restrictions before attempting large continued fractions. The largest-prime base valuation condition suggests further p-adic obstructions, but no argument yet forces every infinite support pattern to fail. The prior D cutoff remains 5M and the unrestricted problem remains open.

### Submission receipt — 22 December 2026

Erdős Problem a Day confirmed receipt **q5pdtn** for [commit 564dd01](https://github.com/mateocebrian2-afk/erdos-850-research/tree/564dd01eb2a889319d9d345bbf78d47f5e2372f7), supplement to pd93h5. Submitted as a partial result: synchronized Pell ranks, unbounded exact fibre recovery for fixed (d,R), canonical endpoint classes, the rank bound and the smaller-start exclusion through 16M. The form credits prior published theorems and Luis Cebrian Fraile's earlier contributions, discloses AI review and its limits, and confirms an email-only review queue; no public posting consent, external verdict, priority determination or human peer review is claimed.

## Contributed inverse-generation and cubic-ratio methods (PRs 3–9), 22 December 2026

Seven contributions prepared with ChatGPT at the request of Luis Cebrian Fraile were merged after the fourteenth result. None changes the smaller-start cutoff or the squarefree-product cutoff; each is a partial result pending external review, with no priority claim. Summary in merge order:

- **INVERSE_RANK_CLOSURE.md (PR 3).** For T_k with k=2^a u, u odd, the ranks of central primes are exactly {2^a v : v | u}. Ordered prime supports can therefore be generated from a pool by trying only rank-closed index sets.
- **ENDPOINT_RANK_POOLS.md (PR 4).** The analogous complete rank theorem for the second Pell component U_k (a Lehmer/Størmer-type primitive-divisor argument, credited) gives an inverse endpoint enumeration. For the pool of primes through 31: 474 of 2,047 parameters survive, 591 centers, all 29 positive extensions fail. Consequence: in any collision at least two of the three positions have a prime divisor above 31.
- **AFFINE_ENDPOINTS.md (PR 5).** Mandatory center primes and external residues become affine F_2 constraints on the squarefree endpoint product; only solution masks are enumerated. A forced-side lemma and Dirichlet construction give infinite families of pools with no gap-two pair at any height.
- **CUBIC_RATIO.md (PR 6).** With U/V=m^3/n reduced, rad(m^2-1) divides U-V, and every prime of V forces v_p(|b-a|)=2v_p(m). Reduced fractions a/b of (n-m)/(m^3-m) with no even positive valuation in |b-a| and b<=2,000,001a are excluded by the pair-radical bound, outside the coordinatewise-divisible branch.
- **CUBIC_RESIDUES.md (PR 7).** Joint residue test for both centers modulo squarefree Q; a uniform modulo-55 obstruction excludes 16 residue classes of U/V when all pool primes are powers of 2 mod 55, with two infinite families showing strict gain over the separate tests at 5 and 11.
- **CUBIC_POWERS.md (PR 8).** Extension to prime-power moduli (support conditions on rad(Q) only), the ternary family Q=(3^d-1)/2, and a negative result: no fixed finite prime set S makes this residue test complete, since infinitely many reduced ratios pass at every modulus supported on S.
- **ENDPOINT_PARITY.md (PR 9).** Keep the two endpoint parity vectors separately, with internal Legendre conditions between them. A simplex-code construction gives pools of size 2^k where the affine test leaves 2^k classes and this test leaves one. On starts 1–100,000 it reduces 23,310 further starts to a single endpoint class.

**Reproduction check, 22 December 2026.** All seven control scripts (`inverse_controls.py`, `endpoint_controls.py`, `affine_controls.py`, `cubic_ratio_controls.py`, `cubic_residue_controls.py`, `cubic_power_controls.py`, `endpoint_parity_controls.py`) pass with assertions enabled on Python 3.13. The recorded `inverse_supports.log`, `endpoint_pool.log`, `affine_endpoints.log` and `endpoint_parity.log` (the latter produced by `endpoint_parity_controls.py`) are reproduced byte for byte. This checks the software, not the proofs.

**Open thread.** PRs 8 and 9 show that fixed local tests leave (0,0) witnesses; the documented next target is to couple local assignments with actual center valuations or Pell ranks (MIDDLE_RANK_RECONSTRUCTION.md), which fix center parity from local data.

## Fifteenth result: smaller-start extension to 30 million, 22 December 2026

The fourteenth-result pipeline (`extend_middle_reconstruct.py`, unchanged; squarefree cutoff 5,000,000; Python 3.13, 4 workers) was run on 16,000,001–30,000,000 in fourteen runs of 1,000,000 starts, each in ten contiguous blocks of 100,000 checked by the script's internal accounting assertions. Every run ends with `Verified ... without a partner height cutoff` and zero `UNRESOLVED`. Totals over the 14,000,000 starts: 2,416,365 have a single-prime coordinate; 1,737,731 baseline parity candidates; 159,241 removed by the D>5M cutoff; 470,744 fixed-sieve survivors; 171,733 survive the middle stage (3 removed by exact reconstruction to the anchor); 158,110 removed by the single-prime linked sieves (121,287 support_joint, 831 new_prime, 35,992 linked_prime) and the remaining 13,623 by the joint sieve. No candidate reached the final Pell stage. Hence **x>30,000,000**, with no bound on y. About two minutes per million starts. The log is `middle_reconstruct_16_30M.log` (the fourteen run outputs concatenated in order). Not independently rerun; no external review.

Next: raise the global squarefree-product cutoff above 5M with `quartic_squarefree.py` and `quartic_anchor_check.py`, which strengthens both the height-free D bound and the interval filter.

## Sixteenth result: squarefree-product cutoff 20 million, 22 December 2026

`quartic_squarefree.py --max-D 20000000 --block-size 100000 --workers 4` (about 55 minutes; the first block, with b up to 10M for small d, dominates) enumerates by Bennett's Theorem 2.2 all 2,042 positive starts with D(t)<=20M, across 2,022 distinct D; greatest start 76,069,501,248 (D=14,066,106). Totals: 12,158,574 squarefree d, 89,027,742 pairs (b,d), 2,813 exact Pell tests. `quartic_anchor_check.py` excludes all 2,042 as anchors (727 single-prime coordinates, 1,240 parity-unique, 75 by final Pell tests on 96 candidates). New `quartic_audit_20m.py` reuses the reviewed audit functions: block accounting and direct checks of every point, 5M list equal to the D<=5M subset, independent divisor-pair count, and direct subset enumeration agreeing at all 1,315 multi-prime anchors. Thus **D(x),D(y)>20,000,000** for every solution. Not independently reviewed.

Next: pass the 20M cutoff to the interval pipeline (it is a stronger valid filter) and extend beyond x>30M.

## Seventeenth result: smaller-start extension to 50 million, 22 December 2026

`extend_middle_reconstruct.py --bound 20000000 --workers 4` (new option; only the audited cutoffs 5M and 20M are accepted) on 30,000,001–50,000,000, twenty runs of 1,000,000 starts in ten contiguous blocks each. Every run ends with `Verified ... squarefree cutoff 20000000 without a partner height cutoff` and zero `UNRESOLVED`. Totals over 20,000,000 starts: 3,344,187 single-prime coordinates; 2,537,337 baseline candidates; 270,928 removed by D>20M; 683,701 fixed-sieve survivors; 291,404 survive the middle stage (6 removed by exact reconstruction to the anchor); 268,702 removed by single-prime linked sieves (207,890 support_joint, 1,470 new_prime, 59,342 linked_prime) and the remaining 22,702 by the joint sieve. No candidate reached the final Pell stage. Hence **x>50,000,000**, with no bound on y. Log: `middle_reconstruct_30_50M.log`. Not independently rerun; no external review.


## Eighteenth result: Arana's criterion, y > 10^12, the fourth-power-free class, D > 10^8 and x > 10^8, 22 December 2026

**Merged earlier work.** This session first merged the unmerged branch `claude/beautiful-ritchie-9k5yt9` (results fifteen to seventeen: x>50M, D>20M). The branch `research/shared-endpoints-20m` (Luis Cebrian Fraile's shared-endpoint work) was not merged; its interval claims (to 22M) are superseded, and its structural content remains to be reviewed.

**Squarefree-product cutoff 10^8.** `bennett_enum.cpp` reproduces the Bennett enumeration without building Pell powers. For each squarefree d it stores the continued-fraction quotients and reduces the fundamental unit modulo whatever is needed: the rank primes p<=N/d and two test moduli built from primes up to 89. It discards a pair (b,d) only when alpha(b) provably does not exist, or when X/b is provably a non-square. Squarefree b are generated by depth-first search over ranked primes of equal 2-adic rank valuation. `bennett_finish.py` decides every survivor exactly with the reviewed Python routines and asserts that the C++ alpha agrees. At N=10^6 and 2*10^7 the output is identical, point for point, to the independent Python lists. At N=10^8: 60,792,693 squarefree d (equal to the Moebius count), 3,771 exact tests, 3,639 starts with 3,618 distinct D, and greatest start 76,069,501,248. `quartic_anchor_check.py` excludes all of them as anchors (1,143 singleton, 2,348 parity-unique, 148 by Pell, 0 unresolved). Hence D(x),D(y)>10^8. QUARTIC_100M.md.

**x>100,000,000.** `extend_middle_reconstruct.py` was run unchanged on 50,000,001–100,000,000 in 50 runs of ten blocks: 50–88M with cutoff 20M, and 88–100M with cutoff 10^8 once that was audited. Totals: 8,080,711 single-prime coordinates; 6,458,787 baseline candidates; 629,581 removed by the D cutoff; 1,780,367 fixed-sieve survivors; 861,600 survive the middle stage (2 reconstructed to the anchor); 794,427 removed by the single-prime linked sieves and the remaining 67,173 by the joint sieve. No final Pell work and zero unresolved.

**x>140,000,000.** The same unchanged `extend_middle_reconstruct.py` (cutoff D>10^8) was run on 100,000,001–140,000,000 in 40 runs of one million starts each; every run ended with "Verified ... without a partner height cutoff" and zero UNRESOLVED (middle_reconstruct_100_140M.log). Totals over the 40,000,000 starts: 6,299,940 single-prime coordinates; 5,239,716 baseline candidates; 1,435,335 fixed-sieve candidates; 761,529 survive the middle stage (7 reconstructed to the anchor); no final Pell work. Together with the earlier intervals, x>140,000,000. A probe of the 'budget' cases (raising the continued-fraction limit from 1500 to 20000) decided most of them but changed no bound, so it was not adopted.

**y>2·10^12.** `radical_ratio_scan` with the new optional LO argument was run on 10^12+1 ≤ n ≤ 2·10^12 (radical_ratio_1e12_2e12.log): no n is flagged with R(n)<20n, 5,000 sampled exact audits agree with the float estimate, and R(n)≥n throughout. With the earlier scan, R(n)≥n for all n≤2·10^12, so every solution has y>2·10^12. (The 'min ratio' line in that log is a cosmetic artefact of an empty flagged set.)

**Arana's repository (commit c134372) checked.** His self-tests pass. We checked by hand Lemma 1 (corrected), Lemma B, Theorem 2 and the density. The reduction R(y) | y-x, so R(y)<y, bounds the larger start, which complements all of our smaller-start bounds. `radical_ratio_scan.cpp` uses a different method (log-weights over prime powers, every flagged n decided exactly by trial division, and an exact audit of about 10^4 sampled estimates). It reproduces his 10^10 list {2,8,48} of n with R(n)<6n, and reaches 10^12 in 80 minutes on 4 cores: R(n)<20n only for n in {1,2,3,4,6,7,8,14,16,24,25,48,80,242}, and never R(n)<n. Hence y>10^12, and y>=21x whenever x<=10^12. PARTNER_HEIGHT_SCAN.md.

**Closing Arana's gap H1.** For fourth-power-free m=ab^2c^3 we have rad(m)^3 = m a^2 b. When n is 0 or 6 mod 8, a factor K = prod a^2 b >= 2 recovers the lost 2^{1/3}. K=1 would force two positive cubes to differ by 1 (8w+1 or 8w-1 a cube with w a cube). Hence R(n)>n for every n with n,n+1,n+2 fourth-power-free, a set of density 0.7774, and in any #850 solution some y+i is divisible by a prime fourth power. FOURTH_POWER_FREE_THEOREM.md, checked numerically to 10^6 (minimum K=75).

Next: the fourth-power corollary should be coupled to the Pell structure of y+1=T_k(d_y). For example, decide whether p^4 | y+1 forces a rank condition, and whether p^4 | y or y+2 forces anything on the canonical endpoint classes. Pushing the R(n) scan beyond 10^12 needs only CPU time (roughly linear). Hercher's two-term classification bound (1.4*10^12, cited by Arana) has not been re-derived here. No human review; the unrestricted problem remains open.

### Eighteenth submission receipt, 22 December 2026

Erdős Problem a Day confirmed receipt **v9g8re** for [commit 2400c47](https://github.com/mateocebrian2-afk/erdos-850-research/tree/2400c47abbea09bffafe8967fe5a98f2a9a47ea3), signed Mateo Cebrián Fraile. Submitted as a partial result: the proof closing Arana's gap H1 (fourth-power-free class), y>10^12, D(x),D(y)>10^8 and x>10^8, crediting Arana, Bennett and Størmer. Public posting consent was given this time, so if published it appears at https://erdosproblemaday.com/submission/v9g8re and is read by mathmining.xyz. No verdict yet.

## Nineteenth step: the Pell form of the excess (a barrier), and integration of the shared-endpoint branch, 22 December 2026

**Excess identity and its Pell form.** See PELL_EXCESS_BARRIER.md. For every n, R(n)^3 E(n) = N A(n), where E is the product of p^(e-3) over primes of exponent e>=4 in N=n(n+1)(n+2), and A is the product of p^2 over exponent-1 primes times p over exponent-2 primes. So in any solution E(y) > A(y), which sharpens the fourth-power corollary (E>1).

Let k be the Pell index of the larger start y. With the classical Chebyshev factorisations (T_k-1=(T_1-1)H^2 and T_k+1=(T_1+1)G^2 for odd k; T_k-1=2dU_m^2 and T_k+1=2T_m^2 for k=2m), the condition becomes a square excess in the remaining sequence terms:
- odd k: xi(H) xi(G) xi(T_k) > y/(2T_1), which is at least about y^(2/3) when k>=3;
- even k: xi(U_m) xi(T_m) xi(T_k) > y/(2 sqrt d), which is at least sqrt(y/2).

By the rank-of-apparition law, everything beyond k^2 must come from Wieferich-type primes, meaning q^2 already divides the term at the rank of q. Unconditional control of such primes is abc-hard; compare Shorey–Tijdeman's conditional result. This route therefore stops here, with one precise conditional statement: if primitive parts are squarefree away from primes dividing the index, only k=1 survives. pell_excess_check.py checks the factorisations and the implication on random small cases.

**Shared-endpoint branch merged.** Luis Cebrian Fraile's branch `research/shared-endpoints-20m` (SHARED_ENDPOINTS.md, LOCAL_TRIPLE_BARRIER.md, LOCAL_TRIPLE_EXAMPLE.md, MIXED_CHARACTERS.md, ONE_INTERNAL.md) is now merged. Its controls shared_controls.py, local_triple_check.py, mixed_controls.py, one_internal.py and mixed_certificates.py were rerun and reproduce their logs byte for byte. Its interval bounds (20M, 22M) are superseded by x>100M. Its local-limitation theorems agree with the barrier above: purely local tests cannot finish the problem.

## Density theorem: almost every start has no partner, 23 December 2026

**State of the repository at this point.** When this result was written, `main` (PRs 1–16) and a parallel line (branches `claude/*` and `research/unit-growth`) had not been merged. Both have since been merged; see "Unification of the two lines" below. Erdős Problem a Day has published one verdict for this project: **PARTIAL** for v9g8re (AI referee seat). The fourth-power-free 0,6 (mod 8) step was singled out as new as far as that reviewer could see.

**Choice of this step.** The documented barrier (PELL_EXCESS_BARRIER.md on the parallel line) shows that the exponential-Diophantine route to a full solution reaches Wieferich-type questions that are abc-hard. Further interval extensions add little. The analytic density results DENSITY_RANK.md and SHARP_RANK.md had never been verified independently or submitted. We therefore rewrote the density statement with a complete written proof. It has been reviewed once, by an AI reviewer, and by no human.

**Result.** DENSITY_THEOREM.md proves that #{x≤X : x has a partner of any size} ≪_ε X (log X)^{-δ+ε}, with δ=(3−2√2)/(7−2√2)=0.04112… > 1/25. The ingredients are Størmer's theorem (with a full proof for non-squarefree D), pairwise distinct squareclasses, the Legendre test E_i, Brun's pure sieve, an explicit Kronecker-character bound, and DENSITY_RANK's geometric-mean step with an optimized split point. The theorem is unconditional and puts no height bound on the partner. It does not show that the exceptional set is finite.

**Numerics (evidence only).** `density/criterion_scan.c` (log `density/criterion_scan.log`) and `density/brute_check.py`. The proportion of x≤X failing at least two positions, a necessary condition for a partner, is 0.2815 at 10^6, 0.2769 at 10^7 and 0.2737 at 3·10^7: a slow decrease after a peak at 10^5–10^6.

**Literature found.** Lebowitz-Lockard, arXiv:2507.09899, was not previously cited in this project. Its Theorem 6 (unconditional) counts pairs with *both* members ≤Y by Y^{1/3+o(1)} for k=3; its Theorem 2 is conditional on its Conjecture 1. With Y=X^{3−η}, it already gives a power saving for starts x≤X whose partner is at most X^{3−η}. Our theorem is new only for starts whose partners all exceed X^{3−o(1)}, plus the partner-free test E_i. Its saving is only logarithmic.

**Adversarial review.** A fresh subagent, not told our verdict, checked every lemma and section. It reproduced the numerics with its own Jacobi-symbol code, tested Lemmas 1.1 and 1.2 on the 9 adjacent two-term pairs and the 21 pairs agreeing at positions 0 and 2 below 10^6, Lemma 3.1 on 131,325 random witnesses, and Størmer on the powers ε^n with 2≤n≤6 for all nonsquare D<1500. Its scripts and logs are archived in density/review/. It found **no error affecting the validity of the proof**. One side remark, the ±1 form of Størmer, was false, and thresholds were left unstated. First-round objections, all addressed:
1. Størmer cited only for squarefree D, and the ±1 remark was wrong → Lemma 1.0 now has a full proof for any nonsquare D.
2. Unstated thresholds → X≥X_0(a) is stated explicitly.
3. Wording in Lemma 3.1 and Section 5(B) (residues coprime to D; absorbing e^{−W}) → fixed.
4. The credit claimed a "single position" reduction that DENSITY_RANK already had → reworded.
5. (SERIOUS for literature and priority, not mathematics.) Missing citation of Lebowitz-Lockard; Zhang link unverifiable → the former cited, the latter removed.
6. A dangling reference to RESEARCH.md → this section.
7. Numerics wording (complement of 71,851; same-project script; checkpoints only at powers of ten) → clarified.

The second round confirmed the new Lemma 1.0 line by line and found no new mathematical error. It raised one more SERIOUS literature point: the first rewrite said Lebowitz-Lockard covers no large partners, which is false up to height X^{3−o(1)}. The literature paragraph now says exactly what is new. Four MINOR wording and record points were also raised: overstatements in this record, the weighted-mean exponent, credits, and the archived scripts. All were fixed. A third pass confirmed these fixes and raised three MINOR wording points: the saving is a power saving only for fixed η; "no mathematical error" was too strong; and the review is by a separate Claude subagent, not an independent one. All three were applied. **No objection remains open.** The review is AI-only, by the same model family; human review is still needed.

**Failed/limited directions recorded.** The split exponent is limited by the harmonic sum over cofactors (Section 4) and by W·2^{−k} against the profile sum (Section 5). The weighted geometric mean A^{1−θ}B^θ with θ=1−log₂(1/ln2) improves δ only from 0.04113 to 0.04126; this is noted in the manuscript but not adopted. Using the *second* failing position, as SHARP_RANK.md proposes with 3−√6, would give a much better exponent, but that note is long, relies on JOINT_RANK's exceptional-character machinery and is unverified.

**Next concrete step.** Verify SHARP_RANK.md Section 3 (two regular witnesses) independently, since it is the route to δ≈0.55. Separately, merge the two repository lines so that `main` reflects results fifteen to nineteen.

### Density theorem submission receipt, 23 December 2026

Erdős Problem a Day confirmed receipt **cg6wez** for [commit 799eb3c](https://github.com/mateocebrian2-afk/erdos-850-research/tree/799eb3cb33f49ee6765c8fabd8c76cf32d56ccf3) (PR #17), signed Mateo Cebrian Fraile, with public-posting consent. It was submitted as a verified partial result: the density theorem, with the method credited to DENSITY_RANK.md (Luis Cebrian Fraile with ChatGPT), Lebowitz-Lockard cited for both-bounded pairs, and the AI-only review disclosed. A confirmation goes by email; the verdict usually follows within a few days. If published: https://erdosproblemaday.com/submission/cg6wez . No verdict yet.


## Unification of the two lines, 23 December 2026

Branch `research/unify` merges `research/density-theorem` (main plus PR 17), `research/unit-growth` and `claude/funny-bohr-xspg2g`. The last three funny-bohr commits (y>2·10^12, the abc note ABC_CONDITIONAL_ANALYSIS.md, the smooth-triple search) were not yet in unit-growth. Conflicts arose only in README.md and RESEARCH.md, where both sides had appended text; both texts are kept. Every Python file compiles. Combined headline bounds at this point: x>140,000,000 and y>2·10^12, both with no bound on the other start; D(x),D(y)>10^8; the density theorem.

The following manuscripts are in the repository but had no entry in this log. They are listed for navigation only, and their claims have not been re-reviewed in this session:
- Luis Cebrian Fraile's PRs 10–16 on `main`: GROWTH_SCREEN.md, EXPONENT_WINDOWS.md, SUPPORT_TRANSFER.md, DENSITY_RANK.md, JOINT_RANK.md, SHARP_RANK.md, SQUARE_PELL.md.
- The `research/unit-growth` commits: UNIT_GROWTH.md, EXPONENT_SYNC.md, THREE_ENDPOINT_PRIMES.md, CUBIC_SPACING.md, RATIONAL_SLOPE.md, PELL_TRANSFER.md, RECIPROCITY.md, FOUR_CLOSURE.md, DYADIC_EXTENSION.md, THUE_RANK.md, JOINT_DEGREES.md, NINTH_POWER.md, ODD_POWERS.md and DEGREE_13.md. Their README entries summarize them.

Next: independent verification of SHARP_RANK.md (two-failure density exponent 3−√6).

## Density theorem, version 2: exponent 1/2, 23 December 2026

**Turning point.** Only after submitting version 1 (cg6wez, exponent 0.0411) did we read JOINT_RANK.md carefully. It already contained a much stronger unverified claim: O(X (log log X)^7/√log X), from weighting starts by the number of small primes at each failing position. That note had never been checked or submitted. A stronger but unverified claim was thus already in the repository and was overlooked. Version 1 is correct but weaker. Lesson recorded: read *every* note in the project before choosing a result to submit.

**Result.** DENSITY_THEOREM.md now proves N(X) ≪ X(log log X)^8/(log X)^{1/2}. The bound also covers the partner-free event "two of the three tests E_t hold". A single test fails for ≪ X(log log X)^8 (log X)^{−(3−2√2)} starts. The proof keeps Section 1 of version 1 (Størmer for non-squarefree D, separation, the Legendre test) and Lemma 2.2. It adds:
- Lemma 2.0, few small primes;
- Lemma 2.1, a weighted Brun sieve by specifications;
- Lemma 2.4, a second-moment bound for L(σ,χ_{cm}) over m via Pólya–Vinogradov;
- Lemma 2.5, weighted reciprocal sums;
- Proposition 4.1, the weighted count;
- Lemma 4.2, special witnesses.

**Checks (evidence only).** `density/weight_identity_check.py` tests the local weight identity of Proposition 4.1 on all witnesses for x≤20,000 with q≤200: 1,453,413 local checks, 0 mismatches.

**Adversarial review.** A fresh subagent, not told our verdict and with no access to the version-1 review, checked every lemma line by line. It verified the Lemma 2.1 algebra and parameters, the Pólya–Vinogradov reduction, the second moment, the local-weight identity and the injectivity of the choice of pair per start. It also wrote its own sympy check of Lemma 3.1 on 162,848 witness/prime cases with x≤30,000. **No FATAL or SERIOUS objection**; it judged Theorems 1 and 2 proved. Eleven MINOR points, all addressed:
- k≥4 rather than k≥8 in Lemma 2.2.
- Notation in Lemma 3.1: the case label is renamed κ, and n_i, H_i are stated.
- Constant 3eL/T in Lemma 2.0.
- E∈[−3/2,0]; the power of log log X is now stated as not optimized.
- The explicit Bonferroni inequality is now written out.
- The Pólya–Vinogradov citation is now to sections, not a theorem number.
- Credits no longer claim the special witnesses or the second moment as new.
- This RESEARCH.md section and the README entry are written.
- The literature paragraph has the precise η condition and mentions Langevin, BSW and Shorey–Tijdeman.
- Remark 1 states the two-test bound; the SHARP_RANK limit is attributed to the "two tests fail" event only.
- The numerics wording is softened.

A second round confirmed the fixes and verified that the two-test statement holds. It raised four MINOR points: a README paragraph (Degree 13) lost in an edit, the wording "step backwards" about version 1, and two inconsistencies in the credits. All four were fixed in commit a7bbed8. **No objection remains open.**

AI-only review (same model family); no human review.

**Next.** Report version 2 to Erdős Problem a Day as a supplement superseding cg6wez. Then verify SHARP_RANK.md Section 3, which would raise 1/2 to 3−√6; it is the limit of the two-test method. Beyond that, new information is needed, such as the 2-adic and Pell structure of the larger partner, to go past (log X)^{0.551}.

### Density theorem v2 submission receipt, 23 December 2026

Erdős Problem a Day confirmed receipt **5ytjnk** for [commit c8dc4cb](https://github.com/mateocebrian2-afk/erdos-850-research/tree/c8dc4cb8b9b1726d3d22ae2f10191e67f3929f39) (PR #19), signed Mateo Cebrian Fraile, with public-posting consent. It was submitted as a supplement that explicitly supersedes cg6wez (exponent 0.0411 → 1/2). It credits JOINT_RANK.md (Luis Cebrian Fraile with ChatGPT) and Lebowitz-Lockard, and discloses the AI-only review. If published: https://erdosproblemaday.com/submission/5ytjnk . No verdict yet.

## Correction: abc does settle finiteness, 23 December 2026

**Error found.** ABC_CONDITIONAL_ANALYSIS.md (commit f3a3bd9, on the funny-bohr line, merged in the unification) claimed that abc gives no finiteness and that $R(n)<n$ is not excluded by abc. This is false, and it contradicted the literature paragraph of DENSITY_THEOREM.md (Langevin). The note applied abc only to $(x+i,d,y+i)$. The triple $(y(y+2),1,(y+1)^2)$ has radical $R(y)\le d<y$, so any solution gives an abc triple of quality above 2. abc then bounds $y$, and the inequality $c<\operatorname{rad}(abc)^2$, which holds for every known triple (record quality 1.6299), excludes all solutions. The note has been rewritten. As far as we can tell, the false claim was not used in any submission or proof (SUBMISSION_NEXT.md and the submission receipts in this log do not mention it).

**Consequence for strategy.** Proposition 2 of the corrected note says exactly what an unconditional proof must do: exclude quality above 2 for $(y(y+2),1,(y+1)^2)$ among the $y$ that have a partner, using the partner in an essential way. The two-term problem stops at quality 1, which abc allows, and that problem has infinitely many solutions.

**Numerics.** `abc_quality.py` ([log](abc_quality.log)): the highest quality for $n\le10^7$ is 1.4557 at $n=48$; $\min R(n)/n=22.82$ over $243\le n\le10^7$, agreeing with PARTNER_HEIGHT_SCAN.md.

## Twentieth step: effective finiteness from the Lean-checked abc inequality, 23 December 2026

**What changed outside the project.** On 7 December 2026 L. Alpöge published 41 Lean statements, including the abc inequality over $\mathbb Q$ with an explicit constant (`AbcInequalityRationals`: $c\le\operatorname{tow}_3(12n+90)\operatorname{rad}(abc)^{1+1/(n+1)}$). The proofs (Alpöge, an anonymous collaborator and Claude) followed on 12 December. A. V. Sutherland's verification reports that every independent checker passes. OpenAI released an independent proof with a weaker explicit constant on 11 December. Neither proof has been refereed by humans. The project had not taken this into account.

**Three directions considered.**
1. Record the consequence for #850: an explicit bound for every pair, and a Lean bridge from the published statement. Certain and quick. The implication from abc is classical, and the finiteness had already been noted (Prizmic's Zenodo list, "850 (partial)"; the Erdős Problem a Day working report). It changes the status of every asymptotic result here.
2. Shrink the bound until a computation can close the gap. This would settle #850 negatively. It needs an abc constant $K\le(2\cdot10^{12})^{1-\varepsilon}$ for some $\varepsilon<1$. The published constants are towers of height 3 (Alpöge et al.) and 6 (OpenAI). The Hexagon preprint's specialised extraction still gives $\log y<2^{31\,403\,743}$, and it relies on an unproved comparison. Not plausible with present tools.
3. Continue the density line (verify SPLIT_DENSITY.md and SHARP_RANK.md). Given direction 1, it improves only a statement that finiteness already supersedes.

Direction 1 was chosen.

**Result.** EFFECTIVE_FINITENESS.md: if $x<y$ and $P(y+i)\subseteq P(x+i)$ for $i=0,1,2$, then $y+1<2^{2^{2^{102}+1}}$. The choice $n=1$ is optimal for this triple. The Lean bridge `lean/Erdos850AbcBridge.lean` takes the published statement as a hypothesis. It proves the bound, the finiteness of the set of pairs, and that the Formal Conjectures statement `Erdos850.erdos_850` is equivalent to a search below the bound. It compiles against the proofs' Mathlib (`d13f23b`, Lean v4.34.1, built from source) with no `sorry` and only the three standard axioms; see lean/Erdos850AbcBridge.log and lean/README.md.

**Consequences.** #850 is effectively finite, but existence remains open. The density theorems are superseded as asymptotic statements; they remain the only results that do not depend on the new proofs. The search bounds and branch exclusions are unaffected, and they are still the only nonexistence results. The submitted density theorem v2 (receipt 5ytjnk) is still correct. A note to the reviewers that finiteness now follows from the new abc proofs may be appropriate. That decision is Mateo's; nothing was sent.

**Next.** Settling #850 now requires either an explicit abc-type inequality for the single family $(n(n+2),1,(n+1)^2)$ with a constant small enough for computation, or a structural argument that excludes small solutions. Neither is in sight.

## Twenty-first step: review of PRs 30–34 and of outside work, 24 December 2026

**Integration.** The branch with the abc correction and EFFECTIVE_FINITENESS.md was rebased onto main after PRs 30–34. The only conflict, in the README, was resolved by keeping both sets of entries.

**CHANGING_PRIMES.md: checked; no error found.** Each step was rederived:
- the identities $Y_iX_j-Y_jX_i=(j-i)(y-x)$ and $rX_j/X_i-1=(j-i)/Y_i$, with both forms nonzero;
- the two upper bounds $6/(x+2)$ and $6/(y+2)$;
- the use of Matveev's bound in degree one (Luca–Oyono, Theorem 2), with $n=f$ or $f+1$ terms, $A_p=\log p$, an extra rational of height at most $L$, and exponents at most $3H$; the constant $C$ dominates the one needed;
- the combination $H<\log6+(\log6+F)F\le4F^2$;
- the explicit inversion $z<6C\log(ez)\Rightarrow z<12C\log(12eC)$, by monotonicity of $z/\log(ez)$;
- the asymptotics, using $f!\le$ primorial, AM–GM on $\sum\log\log p$, and the maximum of $t\log(U/t)$;
- the count $P_{01}P_{02}P_{12}\le2P^2$ for matches (an odd prime changes at one position and so enters at most two ratios).

The bound is effective for every fixed set of changing primes, whatever the unchanged parts.

**CUBIC_QUOTIENTS.md: dependency.** Its exclusion needs the constant-free inequality (J) $c<\operatorname{rad}(abc)^3$. The Lean-checked statements give (J) only with a huge additive constant: for $F=\mathbb Q$, `SlopeTwoExplicit` with $t=0$ reads $\log c\le3\log\operatorname{rad}(abc)+2^{4096^{864}}$. With the reduction (1) of that note, this bounds the loss case effectively, by $\log m<66\cdot2^{4096^{864}}$. It does not exclude the case, and FINITE_LOSS.md already gives a far smaller bound. (J) itself rests on an external spectral input outside its formalization. The license of its certificate repository excludes Anthropic and Claude, so that repository was not used. The conditional status of the exclusion stands.

**Not reviewed in this step:** FINITE_LOSS.md, SHORT_RUNGE.md, MULTIPLICITIES.md and CENTER_RANK_TWO.md. Their conclusions are effective bounds in sub-families, which global finiteness already gives qualitatively; their value is in the smaller numbers. Their lifting computations exclude parameter ranges and would be the part worth auditing first.

**Outside work.** See the new section of RELATED_WORK.md. Nothing found settles the problem or gives a constant small enough for computation. Three items are new to the project:
- Althöfer–Müller (arXiv:2612.20200), on the same quality-above-2 triple;
- the Laishram–Shorey consequence $c<\operatorname{rad}^{7/4}$ of Baker's conjecture;
- Subburam–Thangadurai, already covered by the prime-power theorem.

**Where this leaves the problem.** Every tool now available is either local, and blocked by the barrier notes, or effective with bounds far beyond computation. A proof of nonexistence for an infinite family therefore needs a second stage after Baker's method that does not enumerate starts. The natural candidate is CHANGING_PRIMES with lattice reduction: for a fixed set $S$ of changing primes, the pure $S$-unit form $\log(r_0r_2/r_1^2)$, with $r_i=(y+i)/(x+i)$, has size below $1/(x(x+2))$. A first estimate, by hand and not computed, suggests that reduction stops near $x\le e^{150}$ for $|S|=3$. Below that, the start is not determined by $S$ alone. Finding that missing step is the open research question for the next stage.

## Twenty-second step: lattice reduction for fixed changing primes (a quantified negative result), 24 December 2026

**Goal.** The twenty-first step named the fixed-changing-set route as the candidate for nonexistence in an infinite family. Here its first stage was computed rather than estimated.

**Method.** The pure $S$-unit form $\log(r_0r_2/r_1^2)$ is positive and below $1/(x(x+2))$. It was reduced with exact LLL, starting from CHANGING_PRIMES' explicit bound, and iterated with that note's Matveev comparison. Lemma 1 of the new note shows that at least three primes change. A short argument shows that no pure form is more precise than $1/x^2$.

**Result** (LATTICE_REDUCTION.md, [log](lattice_reduction.log)):
* three primes up to 13: $x<6.2\cdot10^{18}$ and $\log(y+2)<3.5\cdot10^{17}$;
* four primes up to 13: $x<1.1\cdot10^{32}$ and $\log(y+2)<8.7\cdot10^{19}$.

**Checks** ([log](lattice_reduction_check.log)): brute force on small instances, and an independent recomputation from the reduced basis. The recomputation checks unimodularity exactly and uses $\min_j\|b_j^*\|$ in 600-digit arithmetic, so it does not trust the LLL routine.

**Conclusion.** Every bound on $x$ exceeds the verified start bound $1.4\cdot10^8$ by a factor of about $3\cdot10^9$ or more. Closing the gap would need a second-stage constant about $10^6$ times smaller than Matveev's, or a start search to about $10^{18}$. The route therefore gives no exclusion with present tools, and it is set aside. Nonexistence for an infinite family needs control of $\log(X_j/X_i)$ uniformly in $x$; no candidate is known.


## Twenty-third step: four changing primes, 24 December 2026

**Check of PRs 37–39.** All six programs were rebuilt and rerun. Each reproduces its committed log exactly: `changing_sieve.log` from both implementations, `three_changes.log` from both, and `two_powers.log` and `audit_two_powers.log`. The arguments were reread, and no error was found: the progression identity, the tests at changing primes, at 2 and at outside primes, the case split for three primes, and the integrality test of PR 39.

**An answer, in one case, to the question of the twenty-first step.** That step asked for a second stage after Baker's method that does not enumerate starts. For two pure prime-power ratios, PR 39 provides one. Continued fractions list every small value of the two-term form $|a\log p-b\log q|$, and the integrality of $4X/h+2$ then decides each exponent pair. The device needs two pure ratios. With one, the form has at least three terms, and the twenty-second step shows that the reduction then stops far above the start bound.

**Result** ([FOUR_CHANGES.md](FOUR_CHANGES.md)). If exactly four primes change, the largest exceeds 1000; the previous bound was 47. Placements with two pure ratios fall under PR 39. In every other placement, 2 changes at both endpoints, and the exact sieve of CHANGING_SIEVE excludes them at every height. That covers 762,355 sets and 14,484,745 placements, with two independent implementations giving identical counts. One set, $\{2,5,137,647\}$, survived the standard periods, because $136$ and $646$ share the factor 17 while 15840 does not contain it. A fixed rule extends the chain of periods by the missing small factors of $p-1$, and that set dies at $15840\cdot17$.

**Conclusion.** Any match whose changing primes are all at most 1000 has at least five of them. Like every exclusion so far, this concerns a bounded range of prime sets and gives no bound on $|S|$. A proof of nonexistence still needs a uniform argument.

## Twenty-fourth step: the product of the changing primes, 24 December 2026

**Result** ([PRODUCT_CHANGES.md](PRODUCT_CHANGES.md)). Every match has $\prod_{p\in S}p>10^6$; the previous bound was $10^5$. The sieve covers all 319,560 squarefree candidates with at least three prime factors, and their 10,811,198 placements, at every height. It needs no other result. Two implementations give identical counts, and at $10^5$ both reproduce the committed product rows of CHANGING_SIEVE exactly.

**Cost, and a limit of the method.** The heaviest sets contain the primes that would otherwise serve as strong outside primes at the middle periods: $\{2,3,5,7,11,17,19\}$ alone takes about five minutes. The eight smallest primes, needed to raise $\max S\ge19$, did not finish in fifteen minutes. The lifting branches over every exponent at once, and its cost grows quickly with the number of primes and with the bound. Further ranges need a different enumeration (for example a meet-in-the-middle join on the outside-prime residues), not just more time.

## Twenty-fifth step: the largest changing prime, 24 December 2026

**Result** ([LARGEST_CHANGES.md](LARGEST_CHANGES.md)). If $\max S=19$ then $S=\{2,3,5,7,11,13,17,19\}$. Earlier exclusions leave six sets with largest prime 19. A faster join excludes five of them; it fixes the centre residue at an outside prime from the two endpoint residues. Two implementations give identical counts.

**The open set.** The eight primes up to 19 did not finish. One placement, with five free exponents at an endpoint and $R_2=2^a$ pure, ran for half an hour. A chain with an early factor 7 was slower. In that placement $y+2=2^a(x+2)$, $R_1=2^a+(2^a-1)/(x+1)$ and $360\mid a$, which suggests treating pure endpoint ratios analytically rather than by lifting.

**Assessment of the changing-prime line.** Three results today (FOUR_CHANGES, PRODUCT_CHANGES, LARGEST_CHANGES) extend finite ranges of prime sets. Each further step costs more computation for a smaller gain, and none bounds $|S|$. That is the missing ingredient for a proof.

## Twenty-sixth step: the eight primes up to 19, 25 December 2026

**Result.** The open set of the twenty-fifth step falls, so $\max S\ge23$ ([LARGEST_CHANGES.md](LARGEST_CHANGES.md), revised). The decisive change is the chain of periods. Any chain of even periods, each dividing the next, is valid. Running $60,180,360,720$ instead of $60,120,240,720$ brings the outside primes 37 and 181 in at 180, and 41 and 73 at 360, before the paths multiply. The blocking placement died in fifteen seconds, the eight-prime set took seven and a half minutes, and some seven-prime sets went from minutes to seconds. Two implementations give identical counts.

**Correction to the twenty-fifth step.** That step judged the changing-prime line to be at the limit of the method. The limit came from the chain, not from the lifting: the order of periods matters more than the speed of the join. Earlier runs (FOUR_CHANGES, PRODUCT_CHANGES) used the standard chain, which is valid but slower. The question of a bound on $|S|$ is unaffected.

## Twenty-seventh step: sets with largest prime 23, 25 December 2026

Earlier results leave 51 sets with largest prime 23: sixteen of six primes, twenty-six of seven, eight of eight, and the nine primes up to 23. The chain $60,180,360,720$ excludes fifty of them, with identical counts from both implementations ([LARGEST_CHANGES.md](LARGEST_CHANGES.md), Section 5). That took about 2.4 hours of processor time, mostly on the eight-prime sets. So if $\max S=23$, then $S$ is the set of the nine primes up to 23. That set had run for over seven hours without finishing. A scan with a two-minute budget per placement finished 24,434 of its 24,455 placements, unaudited. The 21 left all have 2 alone at one endpoint, a pure ratio $2^a$, beside four to six primes at the other endpoint. An early factor 11 in the chain, suggested by $23-1=22$, made a test set slower.

## Twenty-eighth step: pinned primes, and the bound 29, 25 December 2026

**A new test.** The 21 placements that blocked the nine primes up to 23 all had a pure ratio $2^a$ at one endpoint. A pure ratio $R_j=p^e$ is pinned. Since $R_j\equiv1$ modulo every other odd changing prime, $L\mid e$ with $L$ the lcm of the orders of $p$ there. So $R_j\equiv1$ modulo every prime $\ell\notin S$ with $p^L\equiv1$. At such $\ell$ the progression identity factors as $(R_a-1)(R_b-1)\equiv0$. At any period $M$ this requires $s_a$ or $s_b$ to be an $M$-th power residue modulo $\ell$, whether or not $\ell-1$ divides $M$. For $2^a$ with all primes up to 23 changing, $L=3960$, and dozens of small primes are pinned. That includes 37, 61, 73, 181 and 241, which the plain sieve only reaches at 180 or later.

**Result.** With the test, the nine-prime set dies in about four minutes, and both implementations agree. Together with the twenty-seventh step this gives $\max S\ge29$ ([LARGEST_CHANGES.md](LARGEST_CHANGES.md)). The next bound needs 199 sets, including the ten primes up to 29, which did not finish in nine minutes even with the test.

## Twenty-ninth step: two integral ratios with arbitrary bases, 25 December 2026

**Results.** At each of two divisible positions $Y_j\nmid X_j^4$. For a ratio $p^a$, write $v=\nu_p(X_j)$. [CUBIC_CHANGE.md](CUBIC_CHANGE.md) gives $3a\ge11v$, and [QUARTER_CHANGE.md](QUARTER_CHANGE.md) improves this to $4a\ge15v$ using only Sections 1–4 of the first note. The other integer ratio may be composite.

**Correction and controls.** The sign in the first note's equation (2) and its restatement in Section 6 has been corrected. The original signed searches already used the right orientation. All four earlier programs reproduced their output. A second derivation of the $3a\ge11v$ bound has 23,912 parameter pairs and recovers the same sole pair of positions, sending $(252,254)$ to $(32256,32258)$. The middle loses 11. In the additional range two implementations find nine positive roots, none matching at both positions. A direct scan through $p^v\le4096$ checks the proposed stronger result without the auxiliary equations. See [outputs](quarter_change.log).

**The boundary.** At $4a=15v$ the parameter $E$ in the new proof is one, so the step bounding the base prime by $E$ no longer applies. [STRICT_CHANGE.md](STRICT_CHANGE.md) treats this family separately. The integer $h^{15}D-wN^4$ cannot vanish. A size bound forces $N<2048$ for large $D$, and every remaining possibility gives a polynomial of degree at most five. Two root calculations give no admissible integer roots. This sharpens the result to $4a>15v$. Larger increases and unrestricted nonintegral ratios remain open. Independent review is pending.

## Thirtieth step: a unit-distance divisor descent, 25 December 2026

**Question.** Can a pure ratio $p^a$ with another integral ratio satisfy $a<4v$?

**Result** ([UNIT_GAP.md](UNIT_GAP.md)). For adjacent positions the answer is no. If $v=\nu_p(X)$ and $3v<a<4v$, then $X-e\mid p^a-1$ with $e=\pm1$ forces $p=2$, $v=3$, $a=11$, $X=24$ or 88. The two candidates fail support equality. The smaller exponents are excluded separately. No finite computation is required.

The signed difference of the factors gives a quadratic form of value $\pm N$. Minimizing the absolute second coordinate under two integral transformations forces $N=1$. The resulting recurrence has parameter $D+2$ with $D=p^{4v-a}$. Its only relevant pure power of $p$ occurs at $D=2$. A [direct divisor enumeration](check_unit_gap.py) through $p^v\le16384$ found both predicted rows and no matching triple.

**Remaining cases.** The proof for two even endpoints gives the same bound at odd primes and loses one unit of the initial valuation at 2. At two odd endpoints the normalization is unavailable. The two adjacent powers may also both lie above their thresholds. The unrestricted problem remains open.

## Thirty-first step: controlling the denominators at odd endpoints, 25 December 2026

**Question.** How much of the unit-gap descent survives for two odd endpoints? The rational transformation introduces a denominator of four at each step. After scaling both coordinates by $4^k$, they have the same fixed valuation at 2. In particular neither vanishes. At the first minimum the product of two small scaled coordinates bounds $D=p^{4v-a}$, while the length of the descent gives a lower bound for $M=p^{a-3v}$.

**Result.** [The proof](ODD_DESCENT.md) gives a square-root bound for the deficit at odd endpoints and the computer-assisted inequality $10a>39v$ at any position with a pure ratio and another integral ratio. The discriminant and product searches enumerate 4,657,158 parameter pairs with no positive root. The remaining even-endpoint check at 2 uses 740 verified factor lists. Four pairs pass both endpoints and fail at the middle.

**Two pure powers.** [The corollaries](TWO_POWER_DEFICIT.md) give the full $4v$ threshold at even endpoints as well as adjacent positions. A deficit at odd endpoints forces the order of the other base modulo $p$ to stay unchanged modulo $p^v$. A congruence modulo $p^{2v}$ rules out squares, and an integer estimate rules out the order multiplier three. The other exponent must therefore equal that order, be odd and divide $(p-1)/2$. It remains to exclude this case and to handle two ratios above their thresholds. Independent review is pending.

## Thirty-second step — two powers with one prime fixed, 25 December 2026

**Question.** Could the exceptional odd order from the previous step occur infinitely often with either prime fixed? The proposed answer is no. [The argument](FIXED_BASE.md) uses Laurent's two-logarithm bound with its normalized parameter, giving $b<11000\log p$ and $a<11000\log q$ in the shortfall case. A quantitative form of Ridout's theorem bounds the number of possibilities for the other prime at all heights by counting rational lines.

**Related calculation with both bases variable, 25 December 2026.** The [upper-exponent case](HIGH_POWERS.md) compares $E=p^{a-4v}$ with $Q=p^v$. If $4v\le a\le25v/6$ then $E^6\mid Q$. Imposing the same range at the opposite position forces a lower bound for $N$ and hence two bounded remainders. A polynomial in $E$ has a constant term with only finitely many possible values, and a separate coefficient handles a zero constant. Neither reconstruction in Python nor evaluation in C++ finds an admissible $Q$. This argument covers both gaps without fixing either prime. It leaves larger exponents open.

**Beyond the shortfall case.** If the companion exponent $b\ge2$ is fixed, write $X=At$ at ratio $t^b$ and the other ratio as $cZ^b$ with $Z$ supported on a fixed set of primes. Keeping the constant term $h/b$ in the expansion of the ratio yields a small linear form at $(X,AZ,1)$. Schlickewei's theorem forces a rational relation, and the sole possible integral limit fails the exact equation. This shows that along any infinite family with $p$ fixed the other exponent must grow, and both lower valuations must be negligible relative to the exponent increases. The proof does not eliminate families with both primes varying. Independent review is pending.

## Thirty-third step — two variable prime bases, 25 December 2026

**Question.** What can be proved without fixing either prime? Assume $a<4v$ and write $B=x+1$, $H=(y-x)/(B^2-1)$, $Q=p^v$, $D=p^{4v-a}$. The [two-endpoint comparison](VARIABLE_BASES.md) expresses $4H-B-3e$ as $nQ^2$ and $4H-B+3e$ as a multiple of $q^{2w}$. The middle support forces $\operatorname{rad}(y+1)$ to divide $Dn^2-9$. Checking the first four possible minima gives $|n|^9<2^{19}Q/D^5$. Both programs cover 6,884,860 signed parameter rows. The modular check has one candidate before the reflection divisibility test.

**Consequences.** A nonzero integer divisible by $q^{\min(b,4w)}$ has size less than $q^{2b/3}$. Thus $b>6w$. For every fixed positive margin below eight on the companion ratio $b/w$, we obtain effective finiteness without abc. A shortfall also produces a consecutive pair with quality greater than four. This yields a smaller uniform height cutoff via the explicit abc statement already used in the project. Excluding all shortfalls via a constant-free inequality remains conditional. Neither result settles the high-exponent case. Independent review is pending.

## Two variable bases beyond 25/6, 25 December 2026

**Removing the leading term.** The [25/6 argument](HIGH_POWERS.md) used divisibility by $E^6$. In the [21/5 proof](HIGH_FIFTH.md), subtracting the leading monomial leaves an integer $P$ divisible by $\min(Q,E^6)$. Nonvanishing and a size estimate give $E<2^{48}$ and $Q<2^{240}$ with neither base fixed. For sufficiently large odd bases a positive excess then forces the ratio to be a 21st power. The gap between two such powers reduces the search to a finite first list. GMP finds zero placements across 38,850 first rows. A separate Python implementation uses 43,898 first rows with looser cutoffs and finds zero exact double divisions. These checks use the same mathematical reduction.

**Further range.** Two nonzero integers give an explicit height bound when both normalized exponents lie in $[4,\lambda]$ for fixed $21/5<\lambda<249/59$. Combining with the previous shortfall comparison removes the lower endpoints. For example, at $\lambda=4.22$ we get $\log_2(y+2)<348658$. This gives finiteness only. No abc assumption enters these results. The general two-power case remains open and independent review is pending.

## A symmetric comparison at two positions, 25 December 2026

**Product bound.** The [new proof](SYMMETRIC_GAP.md) compares $V/E^2$ and $V'/F^2$ at the two positions. Multiplying their difference by $(EF)^2$ gives a nonzero integer when at least one excess is positive. Its size, combined with the first comparison, bounds $p^{64v-15a}q^{64w-15b}$ by $2^{44}$ for odd bases and $2^{87}$ in general when the smaller ratio is at least $2^{240}$ and both normalized exponents lie in $[4,64/15]$. The polynomial check uses rational arithmetic.

**Consequences.** Two computations with different parametrizations test the cases strictly below $209/49$. The [shortfall comparison](VARIABLE_BASES.md) covers the range below four. The proposed lower bound includes equality as a possibility. Effective finiteness holds for each fixed upper threshold below $64/15$. At the endpoint either both ratios are 64th powers, which their gap rules out, or at least one prime is bounded. The earlier fixed-base result then gives qualitative finiteness. This leaves the general two-power case open. Independent review is pending.

## Excluding the closed interval up to 64/15, 25 December 2026

**Combining the two integers.** In [the endpoint argument](ENDPOINT_GAP.md), $m=64v-15a$ and $n=64w-15b$ can be zero. The leading powers of the lower entry cancel in $C^4K^6$. Multiplying by $p^m q^n$ gives an integer forced by explicit error bounds to equal $2^{18}h^{38}\kappa^{16}$. The case of odd endpoints at distance two uses divisibility by $2^{14}$ to force equality. Two odd primes would give a pair of 64th powers too close together. With base 2 the equality would make two positive squares differ by one.

**Finite checks.** The large ranges start at a smaller ratio of $2^{320}$ for odd pairs and $2^{640}$ if one prime is 2. GMP tested 1,267,864 candidates below the cutoffs. The Python audit tested 11,578,654 candidates using a separate enumeration. Neither found an exact division by the gap. The proof uses Sections 1–4 of the symmetric comparison and the earlier shortfall result. The qualitative fixed-base argument and the previous symmetric enumeration are unnecessary here. The proposed conclusion is strict, including the endpoint in the exclusion. Independent review is pending.

## Extending the product to negative exponents, 25 December 2026

**Quotient.** In [the signed-exponent argument](SIGNED_GAP.md), $L=(K+cC^2)/M$ is an integer by two congruences, one at each prime power. Its nonvanishing follows from parity after strengthening the size estimates. The new product uses $L^2K^6$ with exponents $56v-13a$ and $56w-13b$. The earlier exponents $64v-15a$ and $64w-15b$ can both be negative. Rounding forces a power of two, contradicting either the gap between 56th powers or the gap between positive squares.

**Coverage.** This step treats the maximum in $(64/15,56/13]$. The smaller ratio cutoffs are $2^{560}$ for two odd bases and $2^{1024}$ for pairs involving 2. Below the cutoffs, GMP tested 1,758,297 candidates and Python tested 231,442, allowing different supersets. Neither found an exact division by the gap. This proposed proof uses the earlier results and no abc bound. When either new exponent is negative the product may again have a denominator. The general problem remains open and independent review is pending.

## Iterated quotients and a strict bound of 109/25, 25 December 2026

**Recurrence.** Keeping the full moduli $Q$ and $W$ in the [local calculation](QUOTIENT_RECURRENCE.md) gives a pair of congruences for $L$ with opposite signs in the coefficient of $C$. Squaring and using $K+cC^2=ML$ propagates those congruences through every depth $j$ for which $E^{j+1}\mid Q$ and $F^{j+1}\mid W$. The resulting remainders retain a gcd divisor even when a further full division is unavailable. The first remainder is strictly negative. Above the stated cutoffs it is smaller in magnitude than its divisor.

**Range.** Two computations cover $(56/13,13/3]$ and $(13/3,109/25]$ for the maximum normalized exponent. GMP tested 26,428,333 candidates and the Python audit tested 1,853,391. Both found zero exact divisions and both logs were reproduced. Effective finiteness holds for every fixed upper threshold below $35/8$. The exponent controlling the error vanishes at $35/8$. The recurrence alone does not establish a size bound or nonvanishing for every later remainder. The general two-power case remains open and independent mathematical review is pending.

## 25 December 2026 · Uniform remainder bounds and the opposite congruences

[REMAINDER_BOUNDS.md](REMAINDER_BOUNDS.md) continues [the quotient recurrence](QUOTIENT_RECURRENCE.md). For $X\ge8R^{1/3}$ above the stated cutoffs, the normalized variables satisfy $2\le t_n\le5/2$ and $-S/14\le z_n\le k/14$. This makes every admissible remainder negative and bounds its magnitude after division by $A_n^2 c^4 M^2$. The first step yields $X^6<2^{23}R^{2+2\gamma}$. At the opposite positions $D\equiv4c^2\pmod W$ and $D'\equiv4c^2\pmod Q$. Their product construction gives an integer strictly between zero and one, including for smaller $X$ where the recurrence estimate is unnecessary.

**Proposed range.** The new strict lower bound for $\max(a/v,b/w)$ is $84/19$, with effective finiteness for fixed upper thresholds below $182/41$. The [GMP search](remainder_gap.log) and [Python audit](audit_remainder.log) found zero exact divisions in 2,591,973 and 54,859 candidate tests respectively. Both logs were reproduced. [Symbolic and rational checks](check_remainders.py) cover the new identities, exponent comparisons and margins. The argument relies on earlier exclusions through $109/25$. Independent review is pending and the general problem remains open.

## 25 December 2026 · Higher orders at two positions

[The new note](CROSS_ORDERS.md) proposes a self-contained computer-assisted proof that two prime-power ratios require $\max(a/v,b/w)>19/3$. For the gap $h=U-R$ and $z=2X_j/(j-i)-1$ with $j>i$, use parity under $(z,h)\mapsto(-z,-h)$ to impose the same weighted vanishing conditions at both positions. The order can be chosen separately for each polynomial. Divisibility and growth force two evaluations to vanish, while their resultant excludes integer $z\ge2$.

**Checks.** The [certificate](cross_orders.json) contains 52 polynomials used on 32 intervals. The [checker](check_cross.py) verifies both endpoint bounds by exact arithmetic and checks all resultants. The finite searches used 484,814 first rows each, with 37,406,060 GMP tests and 99,221 Python tests after different filters. No candidate survived. The third support excludes gap one separately. All three logs were reproduced. No claim is made for all larger normalized exponents. Independent review is pending.

## 25 December 2026 · A strict bound of 7 and the theoretical threshold

[SEVEN.md](SEVEN.md) proposes $\max(a/v,b/w)>7$ when two positions have prime-power ratios. Different weighted orders at the two points make the mixed $(7,6)$ case tractable. If both normalized exponents exceed 6 but neither exceeds 7, a degree below 13 must be 7. Two seventh powers are ruled out directly by their spacing. This leaves an odd search at height below $2^{273}$ with first degree at least 13, alongside the smaller and even cases in the note.

The [exact checker](check_seven.py) verifies 133 polynomial entries across 67 intervals. GMP and Python both found zero survivors, with 40,031,060 and 123,938 tests respectively after different filters. All three logs were reproduced.

[ORDER_LIMIT.md](ORDER_LIMIT.md) treats the existence of coprime polynomials separately. Restriction to the two curves gives a sharp threshold $2/(t(1-t))$ for the strict inequality between the sum of orders and the weighted degree times the cutoff. The minimum over $t$ is 8. The proposed argument yields effective finiteness for each fixed upper bound below 8. It gives no complete exclusion of the interval $(7,8)$. Both arguments await independent review.

## 25 December 2026 — Third position in the two-power case

[THIRD_SUPPORT.md](THIRD_SUPPORT.md) adds an ordinary order at $(0,0)$ or $(3,0)$ to the two weighted orders from [SEVEN.md](SEVEN.md). Up to one power of 2 the third gcd divides both the gap and the shifted coordinate. Six certificates cover 91 intervals with 157 polynomial entries. The exact checker and two finite searches were rerun with matching logs. The proposed explicit bounds are $\Lambda>8,9,10$ for a third reduced denominator at most $A^{3/10},A^{1/6},A^{1/20}$, respectively, where $A$ is the third lower entry.

[THIRD_LIMIT.md](THIRD_LIMIT.md) uses a dimension count modulo a fixed curve to justify a single auxiliary polynomial. For bounded normalized exponents it proposes $\alpha+\beta+g^2\le t(1-t)+o(1)$ effectively, using no abc input. At a cutoff of eight the remaining asymptotic regime requires a third gcd of size $A^{o(1)}$. No full exclusion is claimed. Both arguments await independent mathematical review.

## 25 December 2026 — Third-position multiplicities in both directions

[MULTIPLICITY_GAP.md](MULTIPLICITY_GAP.md) uses weighted vanishing at the remaining position, first in the lower entry and the gap, then in the two entries themselves. For $\Lambda\le8$, the excess products $A/\gcd(A,B^3)$ and $B/\gcd(B,A^{16})$ must exceed $A^{1/100}$ and $B^{1/20}$, respectively. Their prime supports are disjoint. The ten certificates cover 142 intervals with 284 polynomial entries. The finite computations in SEVEN.md and THIRD_SUPPORT.md were repeated with matching logs.

[MULTIPLICITY_POLYGON.md](MULTIPLICITY_POLYGON.md) adds a polygon of local monomial conditions to the two selected prime orders. It gives proposed effective finiteness for every fixed cutoff below $32/3$ under $A\mid B^3$, or below $17$ under $B\mid A^{16}$. The curve argument from THIRD_LIMIT.md is a dependency of this second result only. Both notes await independent review.

## 25 December 2026 — A strict bound of 29/4 and simultaneous local orders

[QUARTER_BOUND.md](QUARTER_BOUND.md) uses the exclusion through 7 to force a degree of at least 29 in the next interval. Three small primes separate the two auxiliary polynomials in each of 49 intervals. The height cutoffs are 609 bits for odd bases and 2500 bits for one even base. Neither search left any candidate. The proposed conclusion is $\Lambda>29/4$ for every match with two prime-power ratios.

[JOINT_CHANGES.md](JOINT_CHANGES.md) treats the two directions of multiplicity change on one polynomial. For $\Lambda\le8$, the product of the excesses beyond factors 4 and 20 must exceed $P^{1/100}$. The 38 intervals use 73 polynomial entries. Separately, under both divisibility bounds, the proposed multiplicity polygon estimate gives effective finiteness for each fixed cutoff below $808/47$. The four new logs were reproduced. Both arguments await independent mathematical review.

## A finite reduction for 15/2 (25 December 2026)

**A uniform bound of 22/3 and a reduction at 15/2, 25 December 2026.** [The proposed proof](HALF_BOUND.md) gives $\Lambda\ge22/3$ for two prime-power ratios. A match with $\Lambda\le15/2$ requires odd bases, coprime exponents, both normalized exponents above 6 and $2^{315}\le P<2^{1344}$. At most 479 exponent pairs survive the numerical restrictions. A [three-prime test at a singular residue](check_faces.py) forces $(A/\gcd(A,B^6))(B/\gcd(B,A^{30}))>P^{1/20}$. [Two-order checks](check_half.log) · [Third-position checks](check_faces.log) · [GMP](half_search.log) · [Python](audit_half.log). Independent review is pending. The general bound above 15/2 remains open.

The third chart now handles a singular common residue using the initial forms of the two cleared polynomials at every possible positive valuation ratio. This uses the support equivalence at the remaining position and the two simultaneous multiplicity orders. Equality at $22/3$ is still possible under the numerical tests. The 479 pairs represent 827 exponent and valuation quadruples before testing the prime bases.

## All 479 degree pairs (25 December 2026)

**A strict bound above 15/2 for two prime-power ratios, 25 December 2026.** The [proposed proof](PAIR_BOUND.md) treats all 479 degree pairs left by the previous reduction. Cross-divisibility and an integer Taylor sieve cover the finite ranges. Two polynomial orders and three-prime separation cover the complementary ranges in 149 intervals. For $\Lambda<8$, a [third-position check](check_excess.py) strengthens the joint excess beyond factors 4 and 20 to $P^{3/20}$. [Sieve log](pair_sieve.log) · [Order checks](check_degree_orders.log) · [Excess checks](check_excess.log). The argument is pending independent review. The strict bound above 8 and the general problem remain open.

The finite search uses three height cutoffs and reproduces all 479 rows on a second run. After the order filter, 1,555,472,860 pair and first-prime combinations required 186,586 exact root checks. No candidates survived. The mixed bounds use separate local orders on each side. The follow-up multiplicity estimate relies on the new lower degree 23 in the open interval between 15/2 and 8.

**A strict bound above 38/5 for two prime-power ratios, 25 December 2026.** The [proposed argument](WINDOW.md) extends the previous strict bound above 15/2. The [finite sieve](window_sieve.log) covers 1,447 degree pairs up to their stated height cutoffs. The [polynomial checks](check_window.log) exclude the complementary heights for $\Lambda\le38/5$. Throughout $\Lambda\le31/4$ the exponents must be coprime, both modular orders must exceed two, and [the third-position tests](check_jointwin.log) force $E_{4,20}>P^{1/4}$ and $E_{6,30}>P^{3/20}$. Independent review is pending. The interval $(38/5,31/4]$ and the general problem remain open.

The cubic argument uses the congruence $l^6\equiv-27\pmod{E^2+EC+C^2}$ for $l=E-C$. The order argument absorbs the valuation of the exponent at small bases. The [degree count](window_cases.log) leaves 662 numerical possibilities through degree 99. Degrees above 99 are still possible at sufficiently large heights.

**A lower bound of 23/3 for two prime-power ratios, 25 December 2026.** The [proposed proof](ORDER_BOUND.md) gives $\Lambda\ge23/3$, in particular $\Lambda>61/8$. The first power of either prime congruent to a sign modulo the other has exponent at least one sixth of the corresponding degree. The [high range](check_order_bound.log) and [two sieves](order_sieve.log) reduce equality to [54 degree pairs and 68 quadruples](order_equality.log) with $D\le52$. Through $31/4$ the [third-position checks](check_order_joint.log) force $E_{8,40}>P^{1/20}$. Independent review is pending. Equality and the general problem remain open.

The order test is applied in both directions. The first sieve covers 627 pairs with degree-dependent cutoffs. The [progression sieve](order_46.log) removes twelve more pairs from the preliminary equality list. The surviving height range at equality is $2^{29D}\le P<2^{1891}$. The 54-pair restriction applies only at equality.

**Four pairs at equality in the 23/3 bound, 25 December 2026.** The [proposed argument](EQUALITY_BOUND.md) reduces the earlier list of 54 pairs at $\Lambda=23/3$ to [four possibilities](equality_cases.log) for two prime-power ratios. In decreasing degree order they are $(23,15),(23,22),(30,23),(38,23)$. The maximum must occur at degree 23 with lower valuation 3. The [third-position checks](check_eq_joint.log) give $E_{8,40}>P^{1/10}$ at equality. Independent review is pending. Strict inequality and the general problem remain open.

The [unequal local orders](check_equality.log) exclude 49 of 68 quadruples at the first threshold. The [progression](eq_progression.log) and [ordinary sieve](eq_other.log) extend the lower height bounds on the remaining 19. The other thresholds then eliminate nine and six cases respectively. The third-position condition is additional and is not required for the count.

## A Lean proof of the bound 29, 25 December 2026

**Goal.** Remove the need for human review of $\max S\ge29$. Three things needed a reader: the soundness of each sieve test, Størmer's theorem behind the parity test, and the faithfulness of the C++ programs.

**Parity cannot be dropped.** With the parity test switched off, no set closes, not even $\{2,3,5\}$. The all-zero digits, which stand for exponents divisible by every period, pass every congruence test. So Størmer's theorem had to be formalised. Klazar's proof reduces it to a prime $p$ dividing the exponent of the fundamental solution. Mathlib's Pell library supplies that every positive solution is a power of the fundamental one.

**Result.** [FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md) and [lean/](lean/) give a Lean 4 proof of $\max S\ge29$ with no `sorry`. The sieve is a Lean program, proved sound, and run by `native_decide` on all 466 sets of at least three primes up to 23, so the result no longer depends on CHANGING_SIEVE or PRODUCT_CHANGES. The same files prove $|S|\ge3$ and that at most one ratio is a square. Only the statement needs a human reader.

**A single degree pair at equality in the 23/3 bound, 25 December 2026.** Under the earlier hypotheses on two prime-power ratios, the [proposed argument](SECANT_BOUND.md) reduces $\Lambda=23/3$ to $(a,b,v,w)=(23,15,3,2)$. The [finite checks](secant_cases.log) and [128 polynomial intervals](check_secant.log) force $2^{920}\le P<2^{1332}$ and $0.44<t<0.495$ or $0.505<t<0.55$. This last case remains open. Independent review is pending.

A secant approximation and a congruence for the offset within each block make the large progressions in $(23,22)$ and $(30,23)$ tractable. Two especially close pairs fail the cross-divisibilities. For $(38,23)$ a direct difference scan reaches $p=2^{42}$ as an exclusive endpoint, meeting the new polynomial threshold of 1596 bits. The [diagnostic run](audit_secant.log) also checks recovery of inserted near-integer points.

**Odd degrees and a strict bound above 192/25, 25 December 2026.** For two prime-power ratios, the [proposed argument](CYCLOTOMIC_BOUND.md) gives $\Lambda>192/25=7.68$. Both degrees must be odd whenever $\Lambda\le31/4$. The [cyclotomic certificates](check_cyclotomic.log) treat all even degrees in this range and close the last case at $23/3$. The [large-size checks](check_strict_bound.log) and [finite searches](strict_tail.log) cover the next two ranges. Independent review is pending.

The new variable is a signed square root of the even power or the base of the fifteenth power. Factoring at the opposite prime reduces the number of linear constraints. An exact binomial expansion and monic division verify 21 polynomials. For the numerical step the earlier coefficients can be reused with new local weights and interval endpoints. The two ranges meet at $215/28$, and oddness raises the smallest possible degree attaining a maximum in the second range to 407.

**Exact orders and a strict bound above 269/35, 25 December 2026.** For two prime-power ratios, the [proposed argument](FULL_ORDERS.md) gives $\Lambda>269/35$. Through $\Lambda\le31/4$ both degrees are prime to 6 and $\operatorname{ord}_p(q)=b$, $\operatorname{ord}_q(p)=a$. A degree divisible by 5 requires $0.36578<t<0.63111$. See the [polynomial checks](check_full_orders.log) and [finite search](full_order_tail.log). Independent review is pending.

The cube-root argument handles both possible cyclotomic factors. For fifth roots, the linear factor alone excludes an order index of 5. The other factor still leaves an open interval. Exact orders restrict the first prime to 1 modulo twice the opposite degree, which enters the two new finite searches.

**Strict bound above 100/13 and exclusion of fifth powers, 25 December 2026.** Under the two-prime-power hypothesis, the [proposed argument](HUNDRED_BOUND.md) gives $\Lambda>100/13$. For $\Lambda\le31/4$ both degrees must be prime to 30. The [fifth-root certificates](check_fifth.log) cover the remaining window separately in three size ranges. See also the [large-size bound](check_hundred.log) and the [first](hundred_tail.log) and [second](fifth_tail.log) finite searches. Independent review is pending.

First the exact orders give the congruence filter used below the 5352-bit threshold. The strict bound then forces the larger degree to be at least 31. For that degree below 85 the possible multiples of 5 have smaller normalized upper bounds, so the fifth-root check uses three different pairs of weights and size thresholds. The two orientations are used separately for the finite search and the local argument.

## A seventh-power window and a rational-ratio extension, 26 December 2026

**The 77/10 bound and rational ratios, 26 December 2026.** For two prime-power ratios, [the new argument](TENTHS_BOUND.md) gives $\Lambda\ge77/10$. Equality requires $(77,10)$ opposite one of [50 degree and multiplicity pairs](check_tenths_all.log). A [separate resultant argument](RATIONAL_TENTHS.md) allows two arbitrary reduced ratios $R=r/s$ and $U=u/v$ when $P=R+U-2\ge2^{600000}$ and $(sv)^{13000}\le P$. Some prime in one of these positions must then have final multiplicity strictly above $87/10$ times its own initial multiplicity. Both results are proposed for independent review.

The finite calculations use exact orders and root intervals. To handle rational ratios we clear the denominator of $h$ and keep the integer $z$. The resultant in the second variable has a nonzero specialization in a fixed finite field, so its lowest nonzero coefficient bounds $|z|$. This works independently of how many primes change. The remaining obstacles are the denominator loss, the size threshold and unrestricted relative increases. See [the resultant log](check_rational_tenths.log).

## Simultaneous denominator and multiplicity bounds, 26 December 2026

**Three rational ratios and a smaller two-ratio threshold, 26 December 2026.** Let $N=x+1$, let $D$ be the product of the three reduced denominators and put $E_m=\prod_{i=0}^2 (y+i)/\gcd(y+i,(x+i)^m)$. The [simultaneous argument](THREE_RATIOS.md) gives $D^5 E_{14}>N^{1/5}$ and $D^5 E_{15}>N^{1/100}$ for $N\ge2^{27}$, without any prime-support assumption. Using the earlier smaller-start exclusion for #850, some final multiplicity must exceed 14 times its initial value if $D\le2$, and 15 times if $D=1$. Separately, [local tests for two rational ratios](LOCAL_RATIOS.md) give the strict 77/10 increase bound from $P\ge2^{15000}$ for integral ratios, with three further ranges allowing larger denominators. [Three-position checks](check_three_ratios.log) and [two-position checks](check_local_ratios.log). Independent mathematical review is pending.

The two arguments use different ways to exclude common zeros. For a pair of rational ratios a single auxiliary prime suffices after checking the denominator case, the unit case and all positive valuation slopes in the two numerator charts. For all three positions the variable is the normalized gap from INTERPOLATION.md. We clear its denominator with $2D$, retain only the prime powers shared by each reduced numerator and the corresponding lower entry raised to $m-1$, and bound the loss over a triangle in the two logarithms of $D$ and $E_m$. The simultaneous bounds still allow large decreases or large increases. In particular they impose no further restriction from a given row when $D>N^\alpha$.

## Increases and decreases of multiplicity, 26 December 2026

**Two-sided multiplicity bounds, 26 December 2026.** The [proposed argument](TWO_SIDED.md) gives ten inequalities for arbitrary pairs. For $N=x+1\ge2^{27}$ they include $D_4E_4>N^{1/8}$ and $D_3E_5,D_2E_7>N^{1/10}$, where $D_K$ counts the excess of lower prime exponents over $K$ times their upper partners and $E_L$ measures the opposite excess. In a match, subject to the earlier smaller-start exclusion, some prime multiplicity must change by a factor strictly above $33/8$ in one direction. If no exponent drops below half its initial value, some exponent must grow by a factor strictly above seven. No integrality hypothesis on the three ratios is needed. [Verification](check_two_sided.log) and [cross-check](audit_two_sided.log). Independent mathematical review is pending.

Use the two centers directly as variables. At each of the three diagonal points impose a weighted vanishing condition in each direction. The two inequalities bound the valuation on an entire interval of ratios of exponents. Outside that interval only the excess matters. The overlap at 2 costs at most the smaller of the two orders even for changes in opposite directions. The certificates cover 58 intervals with 48 pairs of polynomials and 10 elementary witnesses. Extreme changes remain possible and the general problem stays open.

## Simultaneous extreme changes by position

**Simultaneous extreme changes, 26 December 2026.** The [position-dependent bounds](EXTREME_POSITIONS.md) imply that in a match with $N=x+1\ge 2^{27}$ at least two distinct primes change in multiplicity by a factor above three. At least three prime-position pairs exceed a factor of $5/2$, spanning at least two positions. If all changes beyond three are at one position, that position needs a fall beyond five, a rise beyond seven and some change beyond ten. Otherwise two positions have changes beyond three in the same direction. The application to smaller starts uses the earlier computational exclusion. [Verification](check_extreme_positions.log) and [cross-check](audit_extreme_positions.log). Independent mathematical review is pending.

Allow separate weighted orders at each of the three positions, including one-sided constraints. Any two occurrences may be deleted while leaving a product of excesses at threshold $5/2$ greater than $N^{1/200}$. At threshold three the odd primes alone give a product greater than $N^{1/50}$ in a match. The proof uses 24 groups and 107 intervals. It still permits two very large opposite changes in one position and several large changes in the same direction at different positions.

## Large changes in the same direction

**Two large changes in the same direction, 26 December 2026.** The [proposed restrictions](SAME_DIRECTION.md) apply to matches with $N=x+1\ge2^{27}$ and $M=y+1$. If exactly two positions have rises beyond three and no position has a fall beyond three, each of those two positions needs a rise beyond $13/3$. One position needs a rise beyond seven, or beyond eight if the pair consists of both endpoints. If at most two positions have falls beyond three, some rise exceeds $13/4$. For $M\ge N^{169/100}$ at least two positions must have rises beyond three regardless of falls. [Verification](check_same_direction.log) and [cross-check](audit_same_direction.log). Independent review is pending.

The argument uses 16 groups and 46 intervals. For two endpoint rises with no falls beyond three the center supplies an integer $c=N^3/M$. Excluding $c=1$ by the matching condition, one obtains $\operatorname{lcm}(N-1,N+1)\mid(c-1)^3$ and $M<2^{1/3}N^{7/3}$. For the adjacent pair the current upper bound is $M<N^{51/20}$. The intervening ranges remain open.

## Two Taylor conditions and the fifth powers in adjacent entries

**Both endpoints beyond three, 26 December 2026.** Under $2r\le5s$ at every prime occurrence, [the proposed argument](BOTH_ENDPOINTS.md) forces $s>3r$ at three distinct primes, one per position. It combines 83 intervals with an exact sieve using the fifth powers in the two neighbors. If either endpoint has all $3s\le10r$, then [additional estimates](ENDPOINT_ALTERNATIVE.md) require a rise beyond $7/2$ at the center and beyond $16/3$ at the center or the other endpoint. The latter note also gives $F_3D_K^{2/K}>M^{2/K}/26$ for all matches and $K\ge2$ without a fall restriction. [Polynomial checks](check_both_endpoints.log) · [Second calculation](audit_both_endpoints.log) · [Sieve](cube_sieve.log) · [Second sieve](audit_cube_sieve.log). Independent mathematical review is pending.

For an endpoint $x$ with upper partner $y\mid x^3$, charge the loss from the extra Taylor condition at the two neighbors to the product of their maximal fifth-power roots. At moderate heights, large products force a sparse family of simultaneous congruences for $x$. Two sieves checked the same 12,039,384 oriented candidates. The primary computation also treats small centers and the strengthened endpoint bound when $N\le2^{27}$. The case of an endpoint in $(3,10/3]$ at larger heights remains open, as do larger simultaneous rises and unrestricted falls.

## Lifting both endpoint congruences

**A rise beyond ten thirds at an endpoint, 26 December 2026.** If every lower multiplicity is at most $5/2$ times the upper one, the [proposed divisibility argument](ENDPOINT_LIFT.md) forces $3s>10r$ at some prime of at least one endpoint. The product of the two upper endpoint entries after removing their gcds with the corresponding lower cubes exceeds $N^{4/13}$ for $N\ge32$. Here $N$ is the lower center. The first claim uses a [small finite check](check_endpoint_lift.log) with a [separate direct audit](audit_endpoint_lift.log). Independent mathematical review is pending.

The proof records $w_i=\gcd(g_i^2,b_i)$ at each endpoint. The linear forms at the two endpoints give the same residue after adding the corresponding quadratic terms. The resulting integer $Z=3t^2(N^2-1)-4A(A+t)$ is divisible by the product of the two $w_i$, the reduced endpoint denominators and $\gcd(3,v)$. The sign of $Z$ separates the two estimates. Which endpoint carries the stronger rise and whether both must do so remain open.

## Three simultaneous rises and the product of their excesses

**Three simultaneous rises, 26 December 2026.** If no lower multiplicity exceeds $5/2$ times the upper one and the smaller start is at least $2^{27}$, the [proposed certificates](THREE_RISES.md) require a rise beyond $11/4$ at each endpoint and beyond three at the center, at three distinct primes. [Verification](check_rises.log) and [second calculation](audit_rises.log). The [product argument](RISE_PRODUCT.md) gives $F_2D_{5/2}^{16/27}>M^{35/27}/24$ for all matches with $M>N\ge3$, where $F_2$ measures rises beyond two and $D_{5/2}$ measures falls beyond $5/2$. It also treats primes outside any fixed finite set. [Algebra checks](check_rise_product.log). Reviewed by Claude on 27 December ([REVIEWS.md](REVIEWS.md)); the fixed-set estimate also relies on the multiplicity integral of PR 79, which is not on main. Independent human review is pending.

The positional proof treats one choice of position at a time, leaving the other two upper multiplicities unrestricted. The product proof combines two congruences from the common difference before taking absolute values. Both approaches allow all three rises to occur. The fixed-set estimate in Section 4 of RISE_PRODUCT.md uses the earlier proposed multiplicity integral from [PR 79](https://github.com/mateocebrian2-afk/erdos-850-research/pull/79), which targeted a research branch, and the theorem of Bugeaud, Evertse and Győry on the part supported on a fixed set of primes. The explicit estimates are independent of these inputs.

## Successive central quotients

**Central quotient for two endpoint rises, 26 December 2026.** The [proposed descent](CENTER_DESCENT.md) applies to matches with $M=y+1>N=x+1\ge2^{27}$, no fall beyond three and no central rise beyond three. It gives $11/9<\log_N M<1.964$ and excludes $0.61\le M^3/N^5\le1.64$. The reduced denominator of $M/N$ must exceed one. The proof combines two endpoint divisibilities with the reduced central ratio, the Catalan–Mihăilescu theorem and the integral points on $Y^2=X^3+4$. [Exact checks](check_center_descent.log). Independent review is pending.

For $M/N=a/b$ reduced, let $h=N^3/(M b^4)$. An integer $d\ne0$ satisfies $d\sqrt h/2=Jz-1/z$ with $z^2=M^3/N^5$ and $J=(1-N/M)^3/(1-N^{-2})$. This separates the two surviving ranges and gives a different denominator bound on each side. The [verifier](check_center_descent.py) checks nine identities and excludes 5,064 small tuples. Both height ranges still need further arguments.

## Odd prime support of the endpoint quotients

**Prime support of the endpoint quotients, 26 December 2026.** Under the [central descent](CENTER_DESCENT.md) assumptions, the [proposed argument](ENDPOINT_SUPPORT.md) shows that the product of the distinct odd primes of $(M-1)^3/(N-1)$ and $(M+1)^3/(N+1)$ divides $d^2h-4$, which is nonzero, and exceeds 100,000. Hence $M^3/N^5<1/25001$ or $M^3/N^5>25001$. Along any unbounded family in this case, $d^2h$ must grow faster than every fixed power of $\log N$. Growth of $|d|$ alone remains open for unrestricted $h$. [Primary run](check_endpoint_support.log) and [audit](audit_endpoint_support.log). Independent mathematical review is pending.

The argument uses the proximity of the endpoint quotients, Matveev's estimate and an exact enumeration of short vectors. Every residual ratio has only three possible common factors, and a monotone cubic excludes the corresponding center. The [verifier](check_endpoint_support.py) covers 28,478 maximal supports in both runs. The finite exclusion is separate from the asymptotic growth argument.

## Toward 31 with the Lean sieve, 25 December 2026

**Goal.** Raise the Lean bound from 29 to 31. This requires excluding every set of at least three primes up to 29 that contains 29, which is 502 sets, since the product bound is not formalised.

**Run.** The compiled Lean program, with the chain of the bound 29 and pinned primes, closed 466 of the 502 sets within 300 seconds each ([lean_max31_attempt.log](lean_max31_attempt.log)). These are all sets of at most seven primes and ten of eight. The other 36 are 26 sets of eight primes, the nine sets of nine and the ten primes up to 29. A chain with an extra factor 7, which the tests at 29 need because 28 = 4·7, closed $\{2,3,5,7,11,13,23,29\}$ in 521 seconds on a loaded machine. The other eight-prime sets look reachable in a few hours.

**Obstacle.** The ten-prime set is not. One of its hard placements, $\{2,5,13,17,29\}\mid\{11,23\}\mid\{3,7,19\}$, did not finish in 600 seconds, and the earlier C++ run found at least eleven such placements before it was stopped. All of them have an offset with two primes, where the pinned-prime test gives almost nothing (only 37 and 1117 below 5000 for $\{11,23\}$). The bound 31 needs a new test for such offsets, not more computation. The line stops at 29 for now.

## Endpoint multiplicities at finite heights

**Simultaneous endpoint rises, 26 December 2026.** Under the [central descent assumptions](CENTER_DESCENT.md), the [proposed bounds](ENDPOINT_WEIGHTS.md) require a multiplicity rise beyond $9/2$ at both endpoints and beyond $42/5$ at one. If one endpoint has no rise beyond seven, the other needs a rise beyond nine. For even $N$ the two basic thresholds are $24/5$ and $9$. The proof retains powers of endpoint primes and covers 19 cases with 223 intervals. [Checks](check_endpoint_weights.log) and [audit](audit_endpoint_weights.log). Independent mathematical review is pending.

The product of the two integers $\gcd(N+i,M+i)^3/(N+i)$ for $i=\pm1$ divides $4(D-4)^2$. This gives a joint bound involving the reciprocals of $3L_i-1$ for the two maximal rise factors and a lower bound for multiplicities in excess of moving thresholds. The separate divisibility involving $e$ and the small complementary factor give restrictions on $1/\log_2 N$. Recomputing local orders for the [existing coefficients](same_direction.json) gives the finite table. The argument still allows arbitrarily large rises on both sides.

## Concentration at fixed and varying primes

**Concentration of endpoint growth, 26 December 2026.** Under the [endpoint hypotheses](ENDPOINT_WEIGHTS.md) and $\log_N M\to5/3$, the [proposed proof](PRIME_CONCENTRATION.md) bounds the part of $UV$ supported on any fixed finite prime set by $N^{4+o(1)}$, while $UV=N^{8+o(1)}$. Here $U,V$ are the two cubic endpoint quotients. The note also gives explicit inequalities for varying primes and shows that $U/V$ cannot be a proper rational power. [Consistency checks](check_prime_concentration.log). Independent mathematical review is pending.

Use the six integral functions of size $N^{4+o(1)}$ and the slow parameter $D$. Over the field of rational functions in $D$ the dimension grows at most linearly. Including powers of $D$ gives rational bases for the p-adic Subspace Theorem. The fixed-set estimate is ineffective. A separate normalized logarithm estimate shows that if at most two variable primes exceed a fixed rise factor at the endpoints, $\log D\gg(\log N/\log\log N)^{1/3}$, with the implied constant depending on the cutoff. The stronger two-logarithm bound applies only when the reduced fraction itself uses two primes. The case of large varying primes remains open.

## Crossed congruences for the cubic endpoint quotients

**Crossed cubic quotients, 26 December 2026.** Under the [central descent assumptions](CENTER_DESCENT.md), the [proposed congruences](CROSSED_PRIMES.md) reconstruct $N,M,D$ from $U,V$. With exactly two primes in the reduced fraction $U/V$, the odd radical of $UV$ must exceed $2^{34}$. A [primary search](check_crossed_primes.log) and [second implementation](audit_crossed_primes.log) covered 2,893,843,384 prime pairs. The finite exclusion does not cover arbitrary additional primes in the quotients. Independent review is pending.

The identity retains the full upper valuation at odd primes, with an extra power at 3. In the critical regime with one growing exceptional prime per endpoint, each side must separately recover the same $D$ and $N$ even if other bounded rises occur. For the two-prime reduced fraction, the bound on the odd radical implies $M^3/N^5<2^{-32}$ or $M^3/N^5>2^{32}$. The finite proof uses the basic crossed congruences and the two-logarithm estimate of [PRIME_CONCENTRATION.md](PRIME_CONCENTRATION.md). The full reconstruction remains available beyond the search range.

## 26 December 2026 · Short intervals and four independent ratios

**Independent square and cube classes, 26 December 2026.** The [proposed proof](PRIMITIVE_PAIRS.md) shows that the four adjacent ratios within two matching triples are independent modulo squares and modulo cubes. In particular the product of all six entries cannot be a cube. At least two positions must each have two primes with different ratios of final to initial multiplicity. For arbitrary $m>n\ge2^{27}$ and $d=1,2$ the two ratios $(n+d)/n,(m+d)/m$ are independent modulo rational $k$-th powers for every odd prime $k$. The application to smaller starts uses the previous exclusion. [Exact checks](check_primitive_pairs.log). Independent mathematical review is pending.

The Padé argument compares a rational root of a product or quotient with a fractional power of the shorter step ratio. Using two consecutive orders avoids equality with the approximant outside four small cases. For the cubic classes of a whole triple, the four projective directions all have representatives of the form $1+2/t$. The square case uses common primes of Pell solutions for different choices of positions.

The main unresolved issue is how to exclude matches satisfying all these independence conditions. Neither rank four nor primitivity alone contradicts equality of the three supports.

## 26 December 2026 · Counting after removing common valuation ratios

**Counting matching pairs, 26 December 2026.** The [proposed proof](VALUATION_COUNT.md) gives at most $X^{5/19+o(1)}$ matching ordered pairs of triples with both starts at most $X$, and $X^{3/8+o(1)}$ for two positions. If only one start is bounded by $X$, the count is $\ll X\exp(-c(\log X)^{1/3}(\log\log X)^{2/3})$ for some $c>0$, already for two positions. These bounds use no abc estimate. The note also explains why the earlier local tests can coexist with independent power classes. [Checks](check_valuation_count.py) and [output](check_valuation_count.log). Independent mathematical review is pending.

The identity in Section 2 removes a whole group of primes at one position and restricts the adjacent one. The unrestricted estimate uses Matveev and the removal of one prime. For bounded heights, a weighted inequality controls the size of the remaining radical. Recording selected prime powers by the Chinese remainder theorem yields the sharper exponents in Section 6.

Section 8 adapts the earlier local obstruction to keep the four adjacent ratios independent modulo every prime degree. A global solution still needs to exploit exact consecutiveness beyond these congruences. The counting results permit individual exceptions.

## 26 December 2026 · The common difference and a quarter exponent

**The common gap, 26 December 2026.** The [proposed counting proof](GAP_COUNT.md) gives $A_3(X,X)\le X^{1/4+o(1)}$ for both starts at most $X$, improving the previous $5/19$ exponent. For an [individual match](COMMON_GAP.md) with smaller start at least $10^8$, if no multiplicity falls by a factor above $5/2$, all three positions must have a rise beyond two. If one position has no such rise, a fall beyond $17/7$ occurs at another position. With three integral ratios the gap parameter $t=2(M-N)/(N^3-N)$ must have $\omega(t+1)\ge3$, using the earlier independence and smaller-start results. The notes also treat two families by negative Pell equations. [Checks](check_common_gap.py) and [output](check_common_gap.log). Independent mathematical review is pending.

The counting proof records the normalized difference and the primes of decreasing multiplicity. A fourth-power case requires changing to the smaller member to select the moduli. Neither this estimate nor the individual inequalities assume abc. Section 2 of COMMON_GAP.md uses the earlier proposed independence result. Its extension below the stated height uses the separate smaller-start computation.

The remaining difficulty is to exclude a single pair with all three rises beyond two, or with a sufficiently large fall at another position. The count alone cannot exclude either configuration. The restrictions on the multiplier in Sections 2 and 3 of COMMON_GAP.md do not apply to arbitrary rational ratios.

## 27 December 2026 · The larger start beyond 10¹⁸

**Very powerful members, 27 December 2026.** If $R(n)=\operatorname{rad}(n(n+1)(n+2))<Cn$, the member $m$ with the smallest radical satisfies $\operatorname{rad}(m)^3<2Cm$, because the three radicals multiply to at most $2R(n)$. Such $m$ are few: 582,972 below $10^{12}$ for $C=1$. [PARTNER_HEIGHT_1E18.md](PARTNER_HEIGHT_1E18.md) lists them by their radical and factors their neighbours completely. This proves $R(n)\ge n$ for all $n\le4\cdot10^{18}$, hence $y>4\cdot10^{18}$ for every pair; the range above $10^{18}$ took 55 minutes on two cores. The earlier sieve needed 80 minutes on four cores for $10^{12}$; the enumeration needs under three seconds on one.

The run reproduces the earlier sieve's list of $n$ with $R(n)<20n$ to $10^{12}$, a brute-force check to $10^6$, and a second implementation in Python to $10^{12}$. The bound concerns the larger start only. It does not approach the effective upper bound.

**The two smallest radicals, 27 December 2026.** [CUBE_STRUCTURE.md](CUBE_STRUCTURE.md) orders the radicals of the larger triple, $\rho_a\le\rho_b\le\rho_c$. Since their product is below $2y$, $\rho_a^3<2m_a$ and $\rho_a\rho_b^2<2m_b$. With $\kappa(m)=\operatorname{rad}(m)^3/m=\prod p^{3-e}$, the first forces $m_a$ to be a perfect cube or divisible by a fourth power, and the second forces a cube into $m_b$. The two members form an abc triple with $b\in\{1,2\}$ of quality above $1.41$ at the current height. The structure does not transfer to the smaller triple, because the bound is relative to $y-x$, not to $x$. S-unit bounds, Pell regulators and the perfect-cube case were examined and give no exclusion; each needs an abc-strength lower bound for radicals.

