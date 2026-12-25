# Three rational ratios and simultaneous multiplicity inequalities

26 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers, $N=x+1$, $\Delta=y-x$. Index the entries by $i=-1,0,1$. Put $X_i=N+i$, $Y_i=X_i+\Delta$ and reduce $Y_i/X_i=r_i/s_i$. Define
$$
D=\prod_i s_i,\qquad
E_m=\prod_i\frac{Y_i}{\gcd(Y_i,X_i^m)}.
$$
$D$ records all decreases of prime exponents. $E_m$ records the parts of the upper entries whose multiplicities exceed $m$ times the lower ones. These products count each position separately.

## 1. Proposed result

For **arbitrary** $x<y$, each row gives
$$
\boxed{N\ge2^B\quad\Longrightarrow\quad D^{\beta/\alpha}E_m>N^\beta.}
$$
This formulation needs no upper bound on the denominators. For large $D$ it can be automatic. The proof does not assume matching prime supports.

| $m$ | $\alpha$ | $\beta$ | $B$ | Intervals |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 9/10 | 3/2 | 27 | 1 |
| 7 | 7/10 | 7/5 | 27 | 3 |
| 9 | 1/2 | 3/2 | 27 | 4 |
| 11 | 3/10 | 13/10 | 27 | 8 |
| 13 | 1/10 | 1/2 | 27 | 6 |
| 13 | 1/5 | 1 | 50 | 8 |
| 14 | 1/25 | 1/5 | 27 | 9 |
| 15 | 1/500 | 1/100 | 27 | 20 |
| 15 | 7/100 | 2/5 | 64 | 7 |
| 17 | 3/100 | 1/5 | 128 | 8 |
| 19 | 1/200 | 1/25 | 512 | 8 |

**Consequences for a matching triple.** The project's earlier [smaller-start exclusion](README.md) gives $x>140000000$ (see the [last interval](middle_reconstruct_100_140M.log)), so the rows with $B=27$ apply. This use of previous computation is separate from the table proof.

* We obtain $D^3 E_9>N^{3/2}$, $D^5 E_{13}>N^{1/2}$, $D^5 E_{14}>N^{1/5}$ and $D^5 E_{15}>N^{1/100}$.
* If $D\le2$, then $D^5\le32<2^{27/5}$, so $E_{14}>1$. Some prime in some position satisfies $\nu_p(Y_i)>14\nu_p(X_i)$.
* If all three ratios are integers, $D=1$ and $E_{15}>1$, so $\nu_p(Y_i)>15\nu_p(X_i)$ somewhere. This includes even starts regardless of whether the product of the three lower entries divides the gap. A prime in an upper entry also divides its lower partner by the matching assumption.
* The same implication with 17 or 19 in place of 15 holds for $D=1$ when $N\ge2^{128}$ or $N\ge2^{512}$ respectively.

The earlier [degree 13 proof](DEGREE_13.md) uses the denominator of the normalized gap and an lcm. [INTERPOLATION.md](INTERPOLATION.md) develops the three local conditions for higher powers with large constants. Here we retain separate products of the reduced denominators, verify the local inequalities directly, and exclude common zeros by exact resultants over short intervals of the size parameter.

## 2. The normalized gap

Write
$$
H=\frac{\Delta}{N^3-N},\qquad P=N^2H,\qquad Q_i(Z)=\prod_{a\ne i}(Z+a),
\qquad r_i/s_i=1+H Q_i(N).
$$
The indices $a$ run over $-1,0,1$. Since $s_i=X_i/\gcd(X_i,\Delta)$ and the gcd of the two outer entries divides 2, the product of the three $\gcd(X_i,\Delta)$ divides $2\Delta$. In particular $2DH$ is a positive integer. Also
$$
\prod_i r_i=D\prod_i(1+H Q_i(N))
>D P^3(1-1/N^2)^2\ge DP^3/2 .
$$

Set $L=m-1$ and $e_i=Y_i/\gcd(Y_i,X_i^{L+1})$. At any prime $p$,
$$
\nu_p(r_i/e_i)=\min(\nu_p(r_i),\,L\nu_p(X_i)).
$$
Thus $r_i/e_i$ is integral and divides $X_i^L$. Moreover the three $r_i/e_i$ are pairwise coprime. A common prime divides two lower entries, so it must be 2. A positive contribution at 2 requires both an even lower entry and a strict increase there. Two such increases would give multiples of 4 at distance 2.

Suppose the displayed inequality fails in a row. Write $a=\log_N D$, $b=\log_N E_m$ and $u=\log_N P$. Then
$$
a,b\ge0,\quad a/\alpha+b/\beta\le1,\qquad
2-\alpha-1/B\le u\le L+(\beta+1/B)/3 .
$$
The lower bound follows from $2DH\ge1$. The upper uses $DP^3/2<\prod_i r_i\le E_m(N^3-N)^L$.

## 3. Simultaneous integrality

For each supplied $F(Z,V)=\sum c_{ij} Z^i V^j$ with $J=\deg_V F$ and integer $k\ge1$ the verifier checks all three expansions
$$
Q_i(T-i)^J F\left(T-i,\frac{S-1}{Q_i(T-i)}\right).
$$
Every nonzero term $T^c S^l$ satisfies $c+Ll\ge Lk$. In particular, if $l<k$ the coefficient of $S^l$ is divisible by $T^{L(k-l)}$.

Let $G=(2D)^J F(N,H)\in\mathbb Z$. Fix a prime $p\mid r_i/e_i$, so $b_0=\nu_p(X_i)>0$ and $a_0=\nu_p(r_i)>0$. Evaluating at $T=X_i,S=r_i/s_i$ gives valuation at least $k\min(a_0,Lb_0)$ term by term. To transfer this estimate to $G$ it suffices to show
$$
\nu_p(Q_i(N))\le \nu_p(2D).
$$
For odd $p$, both other lower entries are units. For $p=2$, the middle entry has odd neighbours if it is even. If $i$ is an endpoint and $X_i$ is even, $Y_i$ is divisible by 4 and the opposite upper endpoint has valuation exactly 1. If its lower partner has valuation $c\ge1$, its reduced denominator contains $2^{c-1}$. This accounts for $2^c$ in $Q_i(N)$ with the extra factor 2.

Pairwise coprimality gives $\prod_i(r_i/e_i)^k\mid G$. Consequently a nonzero value must satisfy
$$
|F(N,H)|>2^{-J-k}P^{3k}D^{k-J}E_m^{-k}.
$$
This proof allows a prime to decrease in one position, and also allows completely new primes in the upper triple.

## 4. Vanishing and separation

The maximum of $(J-k)a+kb$ on the triangle from §2 is
$$
C=\max\{\alpha(J-k),\,\beta k\}.
$$
Since $H=N^{u-2}$, at both endpoints of each interval we check
$$
\delta_{ij}=i-2j+(j-3k)u+C<0,\qquad
\sum_{i,j}|c_{ij}|\,2^{B\delta_{ij}+J+k}<1.
$$
All upper bounds are rational. Each exponent is affine in $u$ and the sum is convex. With $N\ge2^B$ the triangle inequality contradicts the preceding lower bound unless $F(N,H)=0$. This applies to both polynomials in the interval.

The [resultant routine](check_seven.py) computes their nonzero resultant in $V$ by exact interpolation at integers preserving both degrees. If the bidegrees are $(I,J)$ and $(K,T)$, the Sylvester determinant has $Z$-degree at most $IT+KJ$. A common zero forces the resultant to vanish at the integer $N$, including when a leading coefficient vanishes there. The verifier removes factors at $0,1,-1$ and then excludes all remaining integer roots of absolute value at least 2 by modular evaluation or exact integer roots. This proves the claimed contradiction.

## 5. Reproduction and limits

From repository root, Python 3 and python-flint, assertions enabled, run

~~~sh
python3 check_three_ratios.py > /tmp/three_ratios.out
diff -u check_three_ratios.log /tmp/three_ratios.out
~~~

[Certificates](three_ratios.json) · [Verifier](check_three_ratios.py) · [Log](check_three_ratios.log)

The parameter list is $[L,1000\alpha,1000\beta,B]$. Rows give endpoints in units of $10^{-4}$ and two pairs $[Lk,\text{index}]$ with zero-based indices. Monomials are $[i,j,c_{ij}]$. The search used integer kernels and scaled lattice reduction. Verification uses only the supplied coefficients and the existing arithmetic routines.

These bounds force a tradeoff between decreases and large increases. They leave open configurations that satisfy all the inequalities. In particular, no contradiction for arbitrary multiplicities or general solution of #850 follows.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
