# Incompatible increases and decreases across three positions

26 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers. Put $N=x+1$, $M=y+1$, $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. For a prime $p$ write $r=\nu_p(X_i)$ and $s=\nu_p(Y_i)$ at the position in question. Define
$$
D_K=\prod_{i,p}p^{(r-Ks)_+},\qquad E_L=\prod_{i,p}p^{(s-Lr)_+},\qquad z_+=\max(z,0).
$$
For integer $K,L$ these are products of ordinary integers,
$$
D_K=\prod_i\frac{X_i}{\gcd(X_i,Y_i^K)},\qquad
E_L=\prod_i\frac{Y_i}{\gcd(Y_i,X_i^L)}.
$$
For rational parameters the prime-product definition suffices. The reduced denominator product in [THREE_RATIOS.md](THREE_RATIOS.md) was $D_1$. Here an exponent may decrease substantially before it contributes to $D_K$.

## 1. Proposed bounds

For arbitrary positive $x<y$, each row gives
$$
\boxed{N\ge2^B\quad\Longrightarrow\quad D_K E_L>N^d.}
$$

| $K$ | $L$ | $B$ | $d$ | Intervals |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 4 | 27 | 1/8 | 4 |
| 3 | 5 | 27 | 1/10 | 7 |
| 2 | 7 | 27 | 1/10 | 10 |
| 4 | 4 | 64 | 1/5 | 3 |
| 5 | 4 | 48 | 0 | 4 |
| 5 | 4 | 64 | 1/40 | 4 |
| 3 | 6 | 100 | 0 | 9 |
| 33/8 | 33/8 | 27 | 0 | 7 |
| 21/5 | 21/5 | 64 | 0 | 4 |
| 17/4 | 17/4 | 128 | 0 | 6 |

The estimates do not require matching prime supports. For example $D_4E_4>N^{1/8}$ counts only changes beyond a factor of four in either direction. At $N\ge2^{27}$ this integer product must be at least 11.

**Application to matching triples.** The project's previous [smaller-start exclusion](README.md) gives $x>140000000$ (see the [last interval](middle_reconstruct_100_140M.log)). Subject to that computation, every match is in the $B=27$ range. Since the supports match, $r,s$ are both positive whenever either is positive. We obtain
$$
\boxed{\max_{i,\,p\mid X_i}\max\{s/r,r/s\}>33/8.}
$$
In particular one of the six entries is divisible by a fifth power of a prime. The factor compares the two multiplicities themselves, unlike the relative **increase** used for $\Lambda$ in [TENTHS_BOUND.md](TENTHS_BOUND.md).

More selectively, if $s\ge r/2$ everywhere, then some $s>7r$. If $s\ge r/3$ everywhere, then some $s>5r$. If $s\ge r/4$ everywhere, then some $s>4r$. Each assertion can be read in reverse by contraposition. None requires even a single integral ratio or a bound on the number of primes. The positions of extreme changes are not prescribed.

## 2. Two local inequalities at each of three points

Suppose $D_K E_L\le N^d$ in one row. We have
$$
M^3-M=\prod_iY_i\le E_L(N^3-N)^L.
$$
Since $1-M^{-2}>(1-N^{-2})^L$, this implies $M^3<E_L N^{3L}$. Thus $t=\log_N M$ satisfies $1<t<L+d/3$ (with the same strict inequality for $d=0$). We check the larger closed interval $[1,L+d]$.

For an integer polynomial $F(Z,W)$ and positive integers $n,m$, impose the following two conditions on **every** term $T^c U^e$ with nonzero coefficient in each $F(T-i,U-i)$:
$$
Kc+e\ge n,\qquad c+Le\ge m.
$$
Put
$$
a=\frac{Ln-m}{KL-1},\qquad b=\frac{Km-n}{KL-1}.
$$
The certificates check $a,b\ge0$. Thus $Ka+b=n$ and $a+Lb=m$. At each position and prime, evaluation at $(T,U)=(X_i,Y_i)$ gives
$$
\nu_p(F(N,M))\ \ge\ a\min(r,Ks)+b\min(s,Lr). \tag{1}
$$
Indeed, for $r\ge Ks$ each term has valuation at least $ns$, and for $s\ge Lr$ it has valuation at least $mr$. Between those rays, $(r,s)$ is a nonnegative linear combination of $(K,1)$ and $(1,L)$. Combining the two inequalities gives $cr+es\ge ar+bs$. This proves (1), including zero valuations.

**Combining the positions.** An odd prime contributes a positive right side at most once since it must divide the lower entry there. The prime 2 can contribute twice only at the two even endpoints. In one of these $\nu_2(X_i)=1$, so the bound in (1) is at most $a+Lb=m$. At a possibly different endpoint $\nu_2(Y_i)=1$, giving a bound at most $Ka+b=n$. Taking the larger of the two lower bounds loses at most $\min(n,m)$ from their sum. In particular this accounts for opposite changes at the two endpoints.

Multiplying over primes, for a nonzero value we obtain
$$
|F(N,M)|\ \ge\
2^{-\min(n,m)}\frac{(N^3-N)^a(M^3-M)^b}{D_K^a E_L^b}.
$$
The factors in the denominator only charge the amounts by which $r>Ks$ or $s>Lr$. This is the step that allows unrestricted reduced denominators under a bound on the two excesses.

## 3. Size and simultaneous zeros

Since $N\ge2^{27}$, Bernoulli's inequality gives $(1-N^{-2})^{1000}>1/2$, and the same holds for $M$. Also $D_K^a E_L^b\le N^{d\max(a,b)}$. A nonzero value must therefore have size at least
$$
2^{-C}N^{3a+3tb-d\max(a,b)},\qquad C=\min(n,m)+(a+b)/1000.
$$
For $F=\sum c_{ij} Z^iW^j$ we check at the two endpoints of each interval
$$
\delta_{ij}=i-3a+t(j-3b)+d\max(a,b)<0,\qquad
\sum |c_{ij}|\,2^{B\delta_{ij}+C}<1.
$$
The exponents are affine in $t$, the unrounded sum is convex, and $N\ge 2^B$. The upper bound from the triangle inequality forces $F(N,M)=0$.

Each interval has one of two types of witnesses.

* A single polynomial is literally $(Z-W)^3$ or $(Z-W)^5 W(W-1)(W+1)$. Neither can vanish because $2\le N<M$.
* For a pair of polynomials both must vanish. Their nonzero resultant in $W$ must have the integer root $N$. The [interpolation routine](check_seven.py) computes the resultant at enough degree-preserving integers to recover it exactly. For bidegrees $(I,J)$ and $(A,B')$ the Sylvester determinant has $Z$-degree at most $IB'+AJ$. A common finite zero makes it vanish even at a specialization losing degree. We remove factors at $0,1,-1$ and exclude integer roots of absolute value at least 2 by modular evaluation or exact integer roots.

For example, the first interval with $K=L=4$ uses $(Z-W)^3$, $n=m=3$ and $a=b=3/5$. It expresses the obstruction from the common difference alone. The following intervals use two different polynomials so that larger differences are covered as well.

## 4. Reproduction

Run at repository root with Python 3 and python-flint 0.9.0. Keep assertions enabled.

~~~sh
python3 check_two_sided.py > /tmp/check_two_sided.out
diff -u check_two_sided.log /tmp/check_two_sided.out
python3 audit_two_sided.py > /tmp/audit_two_sided.out
diff -u audit_two_sided.log /tmp/audit_two_sided.out
~~~

[Coefficients and intervals](two_sided.json) · [Main verifier](check_two_sided.py) · [Main log](check_two_sided.log) · [Cross-check](audit_two_sided.py) · [Cross-check log](audit_two_sided.log)

The file follows table order. Parameters are $[K,L,B,d]$. Endpoints are integers in units of $10^{-4}$. A polynomial is $[n,m,\text{terms}]$ with terms $[i,j,c_{ij}]$. The second record is null for a single witness. Integer nullspaces and scaled lattice reduction were used to search. Neither is needed for verification.

The main calculation uses polynomial translation, upward-rounded rational bounds and interpolated resultants. The cross-check uses explicit binomial sums, upper bounds from convexity or repeated integer square roots, and direct multivariate resultants with integer root checks. Both read the same coefficients and use FLINT. They are computational checks of this argument, not independent mathematical review.

The table rules out simultaneous bounds on both directions. It leaves open matches with sufficiently extreme increases or decreases. It gives no general solution of #850.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo Cebrián Fraile's direction. Independent review is pending.
