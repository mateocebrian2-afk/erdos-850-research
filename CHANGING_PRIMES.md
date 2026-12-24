# A height bound using only the primes whose exponents change

Mateo Cebrián Fraile · 24 December 2026 · Erdős #850 · Proposed analytic bound for review

This is a separate application of the two comparisons in [the rank-two note](CENTER_RANK_TWO.md). It works **without a rank hypothesis, divisibility or parity assumptions**. The two-position bound also works without matching prime supports if appearances and disappearances count as changes. Compare the earlier estimates using the [rational multiplier](RATIONAL_SLOPE.md) or [cubic excess](CUBIC_SPACING.md). The invariant here disregards the magnitude of each nonzero exponent change.

Let $1\le x<y$, $X_i=x+i$, $Y_i=y+i$ for $0\le i\le2$. Put
$$
 E_i=\{p:\nu_p(Y_i)\ne\nu_p(X_i)\},\qquad
 P=\prod_{p\in E_0\cup E_1\cup E_2}p.
$$
For each $i<j$ form the reduced rational
$$
 r=\frac{Y_j X_i}{Y_i X_j},\qquad S=\{p:\nu_p(r)\ne0\},\qquad
 P_{ij}=\prod_{p\in S}p.
$$
Then $S\subseteq E_i\cup E_j$. In particular the following bounds apply even if some changes cancel in the ratio.

**Claim for matches.** With $s=\log\log(y+2)$ and $y\to\infty$,
$$
 \log P_{ij}\ge(1/2-o(1))\frac{s\log s}{\log\log s}
 \quad\text{for every pair},\qquad
 \boxed{\log P\ge(3/4-o(1))\frac{s\log s}{\log\log s}.}
$$
In a match, every prime counted by $P$ divides the gap and is present at the same position in both triples. Thus even an unbounded stock of unchanged prime factors cannot support arbitrarily high matches with a fixed set of changing primes.

## Two comparisons

Write $H=\log(y+2)$, $L=\log(x+2)$, $f=|S|\ge1$, and
$$
 C=1.4\cdot30^4(f+1)^{4.5}\prod_{p\in S}(30\log p),\qquad
 F=C(1+\log(3H)).
$$
The exponents in $r$ have absolute values at most $2H/\log2<3H$. By [Matveev's estimate in degree one, Luca and Oyono, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3), using one optional rational factor of height at most $L$ in the second application,
$$
 \begin{aligned}
 0<1-r&=\frac{(j-i)(y-x)}{Y_i X_j}<\frac{6}{x+2},
 &L&<\log6+F,\\
 0<r\,\frac{X_j}{X_i}-1&=\frac{j-i}{Y_i}\le\frac{6}{y+2},
 &H&<\log6+LF .
 \end{aligned}
$$
Here $L>1$ and both forms are nonzero. Therefore
$$
 H<4C^2(1+\log(3H))^2.
$$
For an explicit upper bound take $z=\sqrt H>1$. Then $z<6C\log(ez)$, so
$$
 H<\big(12C\log(12eC)\big)^2.
$$
Indeed $z/\log(ez)$ increases for $z>1$ and the displayed threshold for $z$ exceeds $6C\log(ez)$ when substituted. This already proves effective finiteness for any fixed $S$.

## Growth and the three pairs

Let $U=\log P_{ij}$. Then $U\to\infty$ as $y\to\infty$ by the explicit bound. Since $(f+1)!\le e^U$, we have $f\le(1+o(1))U/\log U$. The arithmetic-geometric mean gives
$$
 \log C\le f\log(U/f)+O(f+\log(f+1))
 \le(1+o(1))U\log\log U/\log U.
$$
In the last step use that $t\log(U/t)$ increases up to $U/e$. The explicit bound yields $s\le(2+o(1))U\log\log U/\log U$. Inverting the eventually increasing function on the right gives the pair bound, as is also seen by substituting $U=(1/2-\eta)s\log s/\log\log s$ for any fixed $0<\eta<1/2$.

For an odd prime the lower triple contains at most one multiple, and so does the upper triple. **In a match** these multiples have the same position, so such a prime can occur in at most two of the three pair ratios. Allowing a third occurrence for 2 costs only one extra factor of 2. Hence for matches
$$
 P_{01}P_{02}P_{12}\le 2P^2.
$$
Multiplying the three lower bounds gives the claimed coefficient $3/4$.

For arbitrary $x<y$ without matching, an odd prime can move between positions and appear in all three ratios. In this generality the pair bounds and explicit finiteness still apply, and $P\ge P_{ij}$ gives the coefficient $1/2$ for the union. The stronger coefficient above is asserted only for matches.
