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

## Next concrete step
Submit this reproducible partial result for independent mathematical review and publish an attributable version. Subsequently investigate arbitrary M via an analytic obstruction controlling the prime factors of M-g and 2M+g, or extend the exact certificate algorithm beyond 1000; explore cases where one or more x+i does not divide y+i via reduced numerator/denominator quotients. These are separate research targets, neither established here.

## Publication status
Public repository: https://github.com/mateocebrian2-afk/erdos-850-research . All 16 published files were checked against their local Git blob hashes. The proof and certificate were submitted using immutable commit `dd7efab957e50fb8a85b7c67a5b3277d2cc19d45` on 2026-12-21 to Erdős Problem a Day, as a partial result. The site confirmed receipt and placed it in the review queue (submission reference TGD4HR). No acceptance or external mathematical verdict has been issued. If published by the catalog, the submission page will be https://erdosproblemaday.com/submission/tgd4hr .
