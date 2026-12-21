# Research log: Erdős problem 850
Date: 2026-12-21

## Status
Computer-assisted partial theorem verified by two exact checkers, including an adversarial AI subagent. No mathematical objections remain from that review. External human review pending. The general question is open.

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
