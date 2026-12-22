# Erdős #850 · Draft for MathMining

**Mateo Cebrián Fraile** · 22 December 2026 · Partial results for review

For positive integers $x<y$ with matching prime supports at offsets $0,1,2$, put $D=y-x$. I would like to submit the following partial results for evaluation.

1. **Quadratic reciprocity.** Either $8\mid D$ or the starts in some order are 0 and 6 modulo 8, with odd parts of the two endpoints divisible by 8 respectively 3 and 1 modulo 4. In particular $v_2(D)\ne2$. If two lower entries divide their respective partners, then $D$ divided by the lcm of those two lower entries cannot equal $2p^h$ for any odd prime $p$ and any $h\ge1$. This removes the exponent restriction in our earlier argument. The [proof](RECIPROCITY.md) is analytic.
2. **Rational multiplier.** Reduce $D/(x(x+1)(x+2))=a/b$. The [reduction](RATIONAL_SLOPE.md) and [extended calculation](SLOPE_3000.md) give $b+2a>3000$ with no height or divisibility hypothesis. The enumeration covers 1,368,093 reduced fractions. The [final log](slope3000.log) gives a rejection for each of the 860 residual assignments. The congruence calculation also works when the reciprocity filter is omitted.
3. **Three Pell cases.** Building on [Luis Cebrian's PR 16](https://github.com/mateocebrian2-afk/erdos-850-research/pull/16), we extended the single-term core bound from one million to ten million for the three patterns in [Pell transfer](PELL_TRANSFER.md). The [checks](pell_transfer.log) exclude all 9,217 distinct starts against partners of arbitrary size. The note gives a separate infinite-family argument for the specified square quotients.

The general problem remains open. These arguments and computations were developed with OpenAI ChatGPT (GPT-6, Codex). Independent review and an assessment of priority would be welcome.
