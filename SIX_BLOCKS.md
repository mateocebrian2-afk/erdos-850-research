# An optimal six-block bound and a conditional radical estimate

Mateo Cebrián Fraile · 23 December 2026 · Research note for review

This note studies Lemma 3 and the fixed-parameter comparison of [An explicit height threshold for the three-term Erdős–Woods problem, v1, 21 December 2026](https://hexagonmath.org/pdf/2612.05329v1). The combinatorial result in Sections 1–2 is independent of the height argument. Section 3 is conditional. The [certificate](six_blocks.py) uses only rational and integer arithmetic. See the [output](six_blocks.log).

## 1. Sharp constant for the block budget

Choose a set $A$ of six distinct positive integers, including 1, with $\sum_{j\in A}j\le35$. For any positive integer $n$ one may choose such a set and positive integers $B_j$ with

$$
n=\prod_{j\in A}B_j^j,\quad U=\prod_{j\in A}B_j^{j-1},\qquad
\log U\ge \frac{1867575}{2069689}\log\frac{n}{\operatorname{rad}(n)}.
$$

This replaces the factor $9/10$ in the preprint's block lemma. The factor displayed here is best possible for **arbitrary integers** and these exact rules. There might be a better bound for $n=N^3-N$.

Let $c_A(v)$ be the minimum number of summands from $A$ adding to $v$, allowing repetitions. Set $c_A(0)=0$ and use $c_A(v)=1+\min_{j\in A,\ j\le v}c_A(v-j)$. At a prime of exponent $v$ the largest exponent achievable in $U$ is $v-c_A(v)$, independently at each prime once $A$ is fixed.

Put $D=2069689$, $F=202114$. The 30 positive integer weights $w_A$ in the checker sum to $D$ and satisfy

$$
\sum_A w_A(c_A(v)-1)\le F(v-1)\qquad(v\ge1).
$$

For $v\le629$ use the recurrence. For larger $v$ use copies of $r_A=\max A$ followed by an optimal decomposition of the remainder. The weighted sum of the **costs** is at most $Sv+T$, where

$$
S=\sum_A w_A/r_A=814894701493/4084080,\qquad
T=\sum_A w_A\max_{0\le i<r_A}(c_A(i)-i/r_A)
=42816625727467/12252240.
$$

Since $S<F$ and $630S+T<630F+D-F$, the claim holds throughout the tail. Multiply the weighted inequality by $\log p$ at each prime and sum. Some single row attains at least the average retained fraction $1-F/D$.

## 2. Optimality even when the row depends on the integer

The second table in the checker gives positive integer masses $z_v$ at 30 exponents. It verifies

$$
\sum_v z_v(v-1)=D,\qquad
\min_A\sum_v z_v(c_A(v)-1)=F.
$$

There are exactly 324 admissible rows, since the largest part is at most 20 and the sum test is explicit. They are all checked using both the recurrence and reachable sums by number of parts.

For each sufficiently large real $T$ choose distinct primes $p_v$ with $\log p_v=T z_v+O(1)$. For instance use separate successive dyadic intervals for tied weights and Bertrand's postulate. Take $n=\prod_v p_v^v$. Its log repeated part is $TD+O(1)$ and even the best row loses at least $TF-O(1)$ from it. The error is uniform over the finite row set. Letting $T$ grow proves optimality. No special polynomial shape of $n$ was used.

## 3. What follows if the comparison holds

**Assumptions.** Use the preprint's Section 5 comparison and its two length tests for every admissible row, together with the upper-test application (8) and the auxiliary polynomial argument giving Proposition 5. We have checked selected numerical inequalities, not the derivation of the comparison from Project 11. In particular Section 8 separates local scales that are tied in the referenced construction, and Section 9 changes the packaged exponent. The validity of those transfers is outside this certificate.

Under those assumptions, with exactly the preprint's height cutoff,

$$
H=\log N\ge2^{31\,403\,743}
\quad\Longrightarrow\quad
\operatorname{rad}(N^3-N)>N^{10163/10000}.
$$

Indeed the selected row still has six parts and sum at most 35. Keep the preprint's $J=7H$, $K=2^{600}$, $e=2^{-22}$ and constants

$$
g_*=\frac{499}{412000}-43e,\qquad
\gamma=\frac{48520\cdot100001}{100000\cdot7\cdot55\cdot412000}+3e.
$$

If the radical were at most $N^\rho$, then $\log(N^3-N)>3H-1$ and the block bound with retained fraction $\beta$ would give

$$
d_w=\frac{\log U}{7H}\ge\beta(3-\rho-10^{-6})/7,\qquad d_w\le3/7.
$$

The checker verifies $d_wg_*-\gamma-2e>e/100>4/K$ at the lower endpoint, both for $(\beta,\rho)=(9/10,1.011)$ and for $(1867575/2069689,1.0163)$. This separates the slack already present in the preprint's final inequality from the improvement due to the new block weights. The assumed lower test gives length at least one, whereas (6) and (8) bound the product of this length and the surplus by $(3d_wg_*+1)/K<4/K$. This is the contradiction.

For two centers $2\le M<N$, write $E$ for the product of the distinct primes of $N^3-N$ missing from at least one corresponding lower entry in which they would be required. More precisely, include $p$ if $p\mid N+i$ and $p\nmid M+i$ for some $i\in\{-1,0,1\}$. Every other prime divides $N-M$. Thus the conditional estimate forces $E>N^{0.0163}$ above the cutoff, since the radical divides $E(N-M)$. This also covers exact matches, for which $E=1$.

The stronger exponent does **not** lower the height cutoff for exact matches. The cutoff arithmetic and a subset of the degree and scale checks are reproduced by running `python3 six_blocks.py`. The result does not verify the preprint as a whole or resolve #850.
