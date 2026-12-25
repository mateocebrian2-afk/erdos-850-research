# Large rational ratios with small denominators

26 December 2026 · Erdős #850 · Proposed computer-assisted result for review

## 1. Statement

Let $x<y$ be positive integers. Write $X_k=x+k$, $Y_k=y+k$. Assume that $X_k,Y_k$ have the same prime divisors at two distinct positions $k=i,j$ in $\{0,1,2\}$. In lowest terms put
$$
R=Y_j/X_j=r/s,\qquad U=Y_i/X_i=u/v,\qquad D=sv,\qquad P=R+U-2.
$$
Here $v$ denotes a denominator. For each of these positions and each prime $\ell$ in its support define the relative change
$$
\lambda_{k,\ell}=\frac{\nu_\ell(Y_k)-\nu_\ell(X_k)}{\nu_\ell(X_k)}.
$$

**Claim.** If $P\ge 2^{600000}$ and $D^{13000}\le P$, then
$$
\boxed{\max_{k\in\{i,j\},\,\ell\mid X_k}\lambda_{k,\ell}>77/10.}
$$
In particular this applies to two integral ratios of arbitrary factorization above the stated size. It permits decreases at other primes. The largest **final** multiplicity relative to its own initial multiplicity exceeds $87/10$.

This proof reuses polynomial coefficients from [the prime-power investigation](TENTHS_BOUND.md). It does not use its lower bounds, order identities or finite sieves. The third position is unused.

## 2. Geometry and local valuations

Assume every increase is at most $77/10$ times the initial multiplicity. For $\ell^a\Vert r$ put $b=\nu_\ell(X_j)$, so $b\ge 10a/77$. Use the analogous convention for $u$ at $i$. In particular $X_j\ge r^{10/77}$ and $X_i\ge u^{10/77}$. The numerators $r,u$ are coprime. A common prime would divide $X_i,X_j$ and hence must be 2, but then both $Y_i,Y_j$ would be multiples of 4 at distance 2.

Write $d=j-i$, $z=2X_j/d-1$, $h=U-R$. We have
$$
z=(X_i+X_j)/d\in\mathbb Z,\quad Dh\in\mathbb Z,\quad zh=P,\quad
(z-1)h=2(R-1),\quad (z+1)h=2(U-1).
$$
Since $(R-1)/(U-1)=X_i/X_j\in[1/3,3]$, both $R,U\ge P/4$. Thus $|z|\ge X_j/2\ge(P/4)^{10/77}/2>P^{1/10}$.

At the first position put $T=X_j/d$, $S=R$, $\sigma=1$. At the second put $T=-X_i/d$, $S=U$, $\sigma=-1$. In both cases
$$
z=\sigma(2T-1),\qquad h=\sigma(1-S)/(1-T).
$$
At a numerator prime we have $\nu_\ell(S)=a$ and $\nu_\ell(T)\ge\max(0,10a/77-\nu_\ell(d))$, the last nonnegativity following from $b\ge1$ and $|d|\le2$. More precisely $\nu_\ell(T)=b-\nu_\ell(d)$. If this is positive, $1-T$ is a unit. Thus
$$
\nu_\ell(h-\sigma)\ \ge\ 10a/77-\nu_\ell(d)
$$
whenever $\nu_\ell(T)>0$, by subtracting $\sigma$ in the second identity.

If $h=1$, apply this observation at every prime of $u$. Each must be 2 and its exponent is at most 15, since $10a/77\le\nu_2(2)+\nu_2(d)\le2$ (also true if $\nu_2(T)=0$). This contradicts $u\ge P/4$. The case $h=-1$ uses $r$ in exactly the same way. Hence $D^2(h^2-1)$ is a nonzero integer. At every numerator prime it has valuation at least $10a/77-\nu_\ell(d)$, using integrality when $\nu_\ell(T)=0$. Coprimality yields
$$
D^2(1+|h|^2)\ \ge\ (ru)^{10/77}/2\ \ge\ (P/4)^{20/77}/2.
$$
If $|h|\le P^{1/10}$, the left side is at most $2P^{1/5+2/13000}$, impossible at our threshold. Therefore $t=\log_P|z|$ lies in $(0.1,0.9)$.

## 3. Vanishing with denominator loss

For each of 83 intervals the [verifier](check_rational_tenths.py) checks two integer polynomials $F(Z,H)=\sum c_{ij} Z^iH^j$. The first two intervals are specified in the verifier and the remaining 81 in [the interval list](reuse_77_6648.json). We ignore the auxiliary primes there. For each polynomial let $J=\deg_H F$. In both cleared expansions
$$
(1-T)^J F\big(\sigma(2T-1),\,\sigma(1-S)/(1-T)\big)
$$
all nonzero terms $T^k S^l$ satisfy $10k+77l\ge n$ for the supplied threshold $n$.

At any numerator prime with $\nu_\ell(T)>0$, each term has valuation at least
$$
k(10a/77-\nu_\ell(d))+la
\ \ge\ n(a/77-\nu_\ell(d)/10)
$$
when the right side is positive, by the weight inequality. If it is nonpositive the same conclusion follows from integrality at $\ell$. Since $1-T$ is a unit here, this lower bound holds for $D^J F(z,h)$. If $\nu_\ell(T)=0$, then $a/77\le\nu_\ell(d)/10$ and global integrality of $D^J F(z,h)$ suffices. The factor 2 can cost at most $n/10$ once across the two coprime numerators. A nonzero value therefore satisfies
$$
|D^J F(z,h)|\ge 2^{-n/10}(ru)^{n/77}
\ge 2^{-n/10-4n/77}P^{2n/77}.
$$

Let $m$ be the number of terms and $B(k)$ the binary length of a positive integer. At both endpoints of the interval the verifier checks, for every term,
$$
600000\left(\frac{2n}{77}-it-j(1-t)-\frac{J}{13000}\right)
>B(|c_{ij}|)+B(m)+\frac{4n}{77}+\frac n{10}.
$$
The expression is affine in $t$. As $D^J\le P^{J/13000}$, each term after scaling has absolute value less than $1/m$ times the preceding lower bound. Thus both polynomials vanish.

## 4. A single elimination argument for arbitrary prime supports

Let $F,G$ be the pair, of $H$-degrees $I,J$ respectively. For every row, specializing $Z=123$ modulo the prime $1000003$ preserves the two degrees and gives gcd 1 in the univariate polynomial ring. Hence $A(Z)=\operatorname{Res}_H(F,G)$ is a nonzero integer polynomial. This prime is used only to certify a polynomial identity property. It may divide any of the input numbers.

Let $b_F,b_G$ be the binary lengths of the sums of absolute coefficients. The coefficient norm (sum of absolute values) is submultiplicative. Expanding the Sylvester determinant, the sum of the products of the entry norms over permutations is bounded by the product of the row sums of norms. Consequently
$$
\|A\|_1<2^L,\qquad L=J b_F+ I b_G.
$$
A common zero at $(z,h)$ over the rationals implies $A(z)=0$, even if the leading coefficients specialize to zero. Since $z$ is a nonzero integer, after removing any power of $Z$ it must divide the lowest nonzero coefficient. Hence $|z|<2^L$. In each row with lower endpoint $t_0$ the checker verifies $L\le600000t_0$. This contradicts $|z|=P^t\ge2^{600000t_0}$.

## 5. Reproduction and limits

From repository root with Python 3 and python-flint, assertions enabled, run

~~~sh
python3 check_rational_tenths.py > /tmp/ratios.out
diff -u check_rational_tenths.log /tmp/ratios.out
~~~

The [log](check_rational_tenths.log) gives a minimum slack of at least 26 bits. The largest scaled resultant threshold is 384744 bits. The vanishing inequalities use the full 600000-bit threshold. No bound is claimed here for the complementary sizes, large denominators or increases above the threshold.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed extension and ran the checks under Mateo Cebrián Fraile's direction. Independent review is pending.
