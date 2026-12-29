# Unequal successor exponents in the class 8 modulo 24

Mateo Cebrián Fraile · Erdős #850 · 29 December 2026

**Partial result submitted for public review.** The problem as a whole remains unresolved in this work.

* [Read the 25-page paper](High850.pdf) or [inspect the LaTeX source](High850.tex).
* [Download the full source archive](https://github.com/mateocebrian2-afk/erdos-850-research/raw/high850-public-review/high850/High850_sources.zip) including the finite tables, reproducibility scripts and two Lean modules. Unzip it in a separate directory and follow its README.
* [Inspect the single-file Lean version](High850.lean) for Mathlib v4.24.0.

## Results to check

For distinct positive centers X,Y congruent to 8 modulo 24, assume matching prime supports of size at most two at offsets −1, 0 and 1. In the branch X = 2^a p^b, Y = 2^c p^d, X+1 = 3^r q and Y+1 = 3^t q^u, take b even, d odd and u odd with u ≥ 3. See Section 1 for the complete hypotheses.

* Section 2 gives gcd(t,u) = 1.
* For X > Y, Theorem 1 and Corollary 1 give Y dividing X, with d = 1 and only ten candidate triples (b,d,u). The remaining exponents and primes still require analysis.
* For Y > X, c < a and t ≥ r, Theorem 2 and Section 11.6 give d > 17b at every height.

Please scrutinize the determinant valuation and normalization in Appendix A, the completeness of the modular sieves and the two-variable certificates in Section 11. Lean checks the power separation and a conditional final elimination for the fourteen rows of Section 8. The full argument still needs independent review.

Prepared with OpenAI ChatGPT assistance in the mathematical arguments, exposition, programming and verification.
