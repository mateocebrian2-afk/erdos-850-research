# Other GitHub work on Erdős problem 850

Reviewed on 21 December 2026 for Mateo Cebrian Fraile's research project. Links point to the revisions examined. Reported computations below are attributed to their authors. We did not reproduce their large searches or audit their Lean builds. This is a targeted comparison, and priority remains open.

For positive integers x < y, the [three-term question](https://www.erdosproblems.com/850) asks for equal sets of prime divisors of x+i and y+i at all i = 0, 1, 2. A bound on y and a bound on x alone cover different regions.

## Searches and structural results

| Source at the reviewed revision | What the repository reports | Relevance to our work |
| --- | --- | --- |
| [GeoYWang / erdos-850-458](https://github.com/GeoYWang/erdos-850-458/blob/774ba28c23b09eb85f50285137048ce0167d4cce/README.md) | No solution for y ≤ 10¹⁸. A separate S-unit enumeration considers x ≤ 10⁷ and y ≤ 10¹⁰⁰. | We take the same x threshold and ask whether all y can be covered. The header of [p850big.c](https://github.com/GeoYWang/erdos-850-458/blob/774ba28c23b09eb85f50285137048ce0167d4cce/code/p850big.c) flags possible floating-point rounding near its upper cutoff. We use neither numerical result as a premise. |
| [saajidchowdhury / erdos-850](https://github.com/saajidchowdhury/erdos-850/blob/6a8d9b11e92fa9b4fd4666a0f19117096a27a1bf/README.md) | No match through y = 5,876,736,000,002. A further rectangle reaches x ≤ 1,455,010,000,000 with y ≤ 10³⁸. The x ≤ 10⁹ computations use height limits of 10¹⁰⁰, 10³⁰⁰ or 10¹⁰⁰⁰ depending on support size. | Much wider x ranges under finite y limits. See also the [paper](https://github.com/saajidchowdhury/erdos-850/blob/6a8d9b11e92fa9b4fd4666a0f19117096a27a1bf/paper.tex) for structural exclusions. |
| [Nawaf Mujtaba, Project OMEGA-850](https://github.com/Epiqplayz/erdos-850-radical-triples/blob/8ec5dab4eb892f4d81906c6991c3174946d546a8/README.md) | The [prime-power theorem](https://github.com/Epiqplayz/erdos-850-radical-triples/blob/8ec5dab4eb892f4d81906c6991c3174946d546a8/paper/erdos850_omega_paper.tex) excludes every coordinate with a single prime divisor using Zsigmondy's theorem. [Zenodo](https://doi.org/10.5281/zenodo.24641496) | We adopt this reduction and include its exceptional cases in our proof. |
| [Christian Hercher / Erdos850](https://github.com/ChristianHercher/Erdos850/blob/54b80aca0fd9b7bc33b13f65cc00b50824e90082/README.md) | CUDA search for two-term matches, including Benelux pairs. See [arXiv:2506.01099](https://arxiv.org/abs/2506.01099). | The first two equalities are necessary. Our sieve uses all three pairs of positions. |
| [Jared Wilder / erdos850-radical-coincidences](https://github.com/jaredwilder/erdos850-radical-coincidences/blob/e4075dfb6d729c5f5ea25cf819212ead518d6b1f/README.md) | No triple with larger member at most 464,637,500,000, using a divisibility condition on the difference. | A separate finite-height comparison. We impose prime divisibility in all three positions. |
| [Mingze Gao / erdos-woods-lean](https://github.com/JonahGao786/erdos-woods-lean/blob/52ae783c03156ce69982fb866ed52228b8ebf476/README.md) | A Lean development for **five** matching positions. | Three matches do not imply five by definition. This does not resolve the target question. |

## Checking a proposed complete proof

The [firesh / jsp-000703 argument](https://github.com/firesh/jsp-000703-three-shift-radical-obstruction/blob/31620e18f1a7487ee0aa05f8e1288b8d63bfee38/README.md) infers that y and y+2 have equal radicals from the two endpoint equalities. Those equalities compare different starts at the same offset. They supply no equality between offsets.

Take x = 4 and y = 16.

| Offset | x+i | y+i | Respective radicals |
| --- | --- | --- | --- |
| 0 | 4 | 16 | 2 and 2 |
| 1 | 5 | 17 | 5 and 17 |
| 2 | 6 | 18 | 6 and 6 |

This refutes the endpoint-only inference. The middle condition fails, so this example leaves problem 850 open. There is also a separate issue in Lemma 2 of that revision. The formula rad(2a) = 2 rad(a) fails for even a, and the integers 2 and 4 have equal radicals despite differing by two.

## Consequence for our search

Our [previous pairwise rank criterion](https://github.com/mateocebrian2-afk/erdos-850-research/blob/d07ae16bceccd2b1e47ca83e5fe3f2064da2366e/PAIRWISE_SUPPORT_RANK.md) left 11,804 starts out of 100,000 undecided by that criterion. Instead of truncating the exponents of y+i, we enumerate their possible parities and apply [Størmer's theorem, as presented by Klazar, Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf). For each pair and admissible parity pattern, at most one Pell solution can realize its prime support. The resulting calculation covers x from 1 through 10,000,000 without a height cutoff on y. The proof, code and audit log accompany this survey in the research repository. The unbounded range of x remains open.

Other context includes the [Erdős Problem a Day report](https://erdosproblemaday.com/report/850) and the [teorth catalog](https://github.com/teorth/erdosproblems). No global solution or priority claim is made.

## Literature and external inputs, reviewed 24 December 2026

| Source | What it gives | Status for this project |
| --- | --- | --- |
| Alpöge, an anonymous collaborator and Claude, `AbcInequalityRationals` ([statements and readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude), [verification](https://math.mit.edu/~drew/alpoge-anon-claude/)) | abc with explicit constant $\operatorname{tow}_3(12n+90)$ at exponent $1+\frac1{n+1}$ | Lean proof passes every checker; not yet refereed by humans. Gives [EFFECTIVE_FINITENESS.md](EFFECTIVE_FINITENESS.md). |
| Same source, `AbcInequalityRelative.SlopeTwoExplicit` | for $F=\mathbb Q$, $\log c\le(2+\frac1{t+1})\log\operatorname{rad}(abc)+2^{(4096(t+1))^{864}}$ | Same status. Its slope exceeds 2, so it gives nothing for the triple $(y(y+2),1,(y+1)^2)$. With $t=0$ it bounds the loss case of [CUBIC_QUOTIENTS.md](CUBIC_QUOTIENTS.md) only effectively, not by exclusion. |
| OpenAI, *The abc conjecture* (11 December 2026, [openai/math](https://github.com/openai/math)) | independent proof; explicit form with a tower of height 6 (as reported) | Lean statement not read here. |
| Hexagon [2612.05329v1](https://hexagonmath.org/pdf/2612.05329v1) | $\log y<2^{31\,403\,743}$ for every pair | Rests on a comparison stated without proof ([SIX_BLOCKS.md](SIX_BLOCKS.md)). |
| Q. Ju, Hexagon [2612.03879v2](https://hexagonmath.org/2612.03879v2) | the constant-free inequality $c<\operatorname{rad}(abc)^3$ (used conditionally in [CUBIC_QUOTIENTS.md](CUBIC_QUOTIENTS.md)) | By its own account it rests on an external spectral inequality that lies outside its formalization. The license of its certificate repository excludes Anthropic and Claude, so this review did not use that repository. Unestablished here. |
| I. Althöfer and K. Müller, [arXiv:2612.20200](https://arxiv.org/abs/2612.20200) | de Weger's split of the quality of $(y(y+2),1,(y+1)^2)$ into an approximation gain and a power gain; for a pair, the larger of the two exceeds $\sqrt2$; bounds for the classical two-term family | Only the abstract was read: the full text could not be fetched (the fetch service's rate limit). Does not claim a resolution. |
| Laishram and Shorey, cited in Shorey–Tijdeman ([arXiv:1612.05438](https://arxiv.org/abs/1612.05438), §9) | Baker's explicit abc implies $c<\operatorname{rad}(abc)^{7/4}$ | Conjectural input; with it, no pair exists (quality above 2). |
| S. Subburam and R. Thangadurai, [On Erdős–Wood's conjecture](https://www.hri.res.in/~thanga/papers/paper42.pdf) | no partner at offsets 1, 2 when $x+2$ is a prime power and $x+1$ is squarefree | Already covered: no coordinate of a pair is a prime power (Zsigmondy; Mujtaba's prime-power theorem, table above). |
| M. V. Prizmic, [Zenodo list](https://zenodo.org/communities/prizmic-mathematics/records) | lists #850 as "partial" among the Erdős problems whose conditional resolutions become unconditional | Consistent with EFFECTIVE_FINITENESS.md. |
| [erdosproblems.com/850](https://www.erdosproblems.com/850), [677](https://www.erdosproblems.com/677), [678](https://www.erdosproblems.com/678), [686](https://www.erdosproblems.com/686) | #850 open (page last edited 28 September 2025); #677 (equal lcm of blocks) has finiteness for fixed length by Thue–Siegel; #678 solved | No result usable for #850 beyond what is listed above. |
