# An exclusion for the remaining even Pell index

Under [the basic hypotheses](README.md) with at most nine primes, omit the table of doublings. Suppose $k=-1$ and the small changing prime is the selected fall at $+1$. Then **$M+1$ cannot be a square for sufficiently large $M$**.

By [PR 119 §7](../gap-indices/README.md) this leaves upper index two only when the small prime is the selected fall at the center. In that case [PR 120 §2](../gap-classes/README.md) requires the two retained center rows to have odd determinant. Thus in the table of the main note an upper index two requires $f=0$, $e=+1$, **odd excess $d$ and odd lower exponent of the other center rise**. Indeed the determinant is $-d r_2$.

## 1. Coordinates

Assume a sequence with $M\to\infty$ and put
$$
B^2=M+1,\qquad U=X_1/B,\qquad H=\sqrt{nm},\qquad H^2=(UB-2)(B^2-2).
$$
Write $J$ for the reduced denominator of $U$. Then $J^2=F_1\le Z$. For $S=\{2,3\}$, the only primes of $X_1$ outside $S$ are the two retained rises, and the part of $Y_1$ in $S$ divides $c_1$. Thus the part of the numerator of $U$ outside $S$ is at most $\sqrt{c_1}$. This follows prime by prime from $2(r-w/2)_+=(2r-w)_+$ at a rise.

For each of $U,B,H$ the sum of log magnitudes at $\infty,2,3$ and the possible loss at 2 and 3 satisfy the following upper bounds in units of $x=\log M$, up to $o(1)$.

| Quantity | $U$ | $B$ | $H$ |
|---|---:|---:|---:|
| $\sum_{v=\infty,2,3}\log\lvert\cdot\rvert_v/x$ | .005 | .5 | 1 |
| $\sum_{v=2,3}\log^+\lvert\cdot\rvert_v^{-1}/x$ | .505 | .005 | 1 |

For the first loss use the entire numerator $JU\le M^{.005}\sqrt{M+1}$. All three real values exceed one for large matches.

Let $q_1,q_2$ be the retained center primes and put $a_i=\min(r_i,w_i/2)$. They are odd and outside $S$ eventually. We have
$$
\prod_i q_i^{a_i}\ge g_0/c_0\ge \sqrt{M/(2Z)}/Z\ge M^{.485}/\sqrt2 .
$$
Indeed the remaining powers of $g_0$ divide $c_0$ and the loss $r_i-a_i$ at a rise is at most $(2r_i-w_i)_+$. The second bound uses $c_0 M=F_0 g_0^2$.

Since $B^2\equiv1\bmod q_i^{w_i}$ and $UB\equiv1\bmod q_i^{r_i}$, there are signs $b_i,h_i$ such that
$$
B\equiv b_i\pmod{q_i^{w_i}},\qquad U\equiv b_i\pmod{q_i^{r_i}},\qquad H\equiv h_i\pmod{q_i^{r_i}}.
$$
The last congruence uses $H^2\equiv1\bmod q_i^{r_i}$. Fix the signs on a subsequence.

## 2. A fixed dimension

Take the $4148$ monomials $U^a B^b H^j$, $0\le a\le121$, $0\le b\le16$, $j=0,1$. At each of the two points $(b_i,b_i,h_i)$ expand $H$ as the formal square root with the indicated sign. Its expansion in $U-b_i,B-b_i$ has rational coefficients integral at all odd primes by recursive division by $2h_i$. It converges at the given local values and has the required sign.

Impose vanishing of the terms of weighted degree less than 24 in these coordinates, with weights one and two. The cost per point is at most $\sum_{b=0}^{11}(24-2b)=156$ rational conditions. An integral basis over the rationals of the resulting space thus has dimension $D_0\ge3836$. Evaluate this basis and multiply by
$$
J^{121}/(q_1^{24a_1}q_2^{24a_2}).
$$
The exponents in the denominator are integers, and the vector is integral by the congruences, since $q_i\nmid J$. Its norm is $O(M^{71})$ by the degree ranges.

Apply the pivot argument of [WEIGHTS §3](WEIGHTS.md) at the same three places. The common factor costs at most $(.005\cdot121-.48\cdot24)x$ per coordinate for large $M$. The total log product, divided by $x$, is at most
$$
\begin{aligned}
 &4148(.0025\cdot121+.25\cdot16+.5)\\
 &+312(.505\cdot121+.005\cdot16+1)\\
 &+3836(.005\cdot121-.48\cdot24)+o(1)
 =-2547.45+o(1).
\end{aligned}
$$
This suffices for exponent one in the Subspace Theorem. The monomials are formally independent since the radicand has a simple zero in $U$ over $\mathbb Q(B)$. A fixed nontrivial relation on the basis would yield a fixed curve in $n,m$ by substituting $U=(n+2)/B$, taking norms over $H,B$ and clearing denominators. [PR 120 §3](../gap-classes/README.md) gives the contradiction. The threshold is ineffective.
