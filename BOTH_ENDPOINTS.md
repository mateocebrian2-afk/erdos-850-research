# Both endpoints must have a rise beyond three

26 December 2026 · Erdős #850 · Proposed computer-assisted partial result for review

Let $M>N\ge3$ and assume that $X_i=N+i$ and $Y_i=M+i$ have the same prime divisors for $i=-1,0,1$. At each prime occurrence write $r=\nu_p(X_i)$ and $s=\nu_p(Y_i)$. A lower center $N=2$ cannot match a larger one, since only 1 has empty support. Write $L_i=\max_{p\mid X_i}s/r$.

**Theorem proposed for verification.** If $2r\le5s$ at every occurrence, then
$$
 \boxed{ L_{-1}>3,\qquad L_0>3,\qquad L_1>3. }
$$
The three witnesses must be distinct primes. Only 2 could be shared at both endpoints, and one of two even upper endpoints has valuation one. For $N\le2^{27}$ both endpoints in fact require $L_i>10/3$.

This strengthens the $11/4$ bound at each endpoint in [THREE_RISES.md](THREE_RISES.md). The center for $N-1\ge2^{27}$ follows from the result there. The small cases below do not require a separate prior exclusion of starts. The [earlier endpoint lift](ENDPOINT_LIFT.md) shows that at least one endpoint exceeds $10/3$ at every height. See also the [restrictions on the remaining case](ENDPOINT_ALTERNATIVE.md).

## 1. Set-up and finite reduction

Choose either endpoint and call its entries $x,y$. The other two positions have entries $x+\eta,y+\eta$ and $x+2\eta,y+2\eta$, with $\eta=1$ on the left and $-1$ on the right. Suppose $L_i\le3$ at the chosen endpoint. Then $y\mid x^3$, so $T=\log_x y$ satisfies $1<T\le3$.

For a positive integer $n$ write
$$
 k(n)=\prod_{p^r\parallel n}p^{\lfloor r/5\rfloor}.
$$
If $2r\le5s$, then $(r-2s)_+\le\lfloor r/5\rfloor$. This allows a stronger Taylor condition in the polynomial construction with a loss controlled by fifth powers in the two neighbors. Put $K=k(x+\eta)k(x+2\eta)$.

| Range of $x$ | $B$ | $\kappa$ | Polynomial intervals | Remaining sieve |
| --- | ---: | ---: | ---: | --- |
| $2\le x<2^{22}$ | — | — | 0 | All |
| $2^{22}\le x<2^{26}$ | 22 | $1/12$ | 17 | $K^{12}>x$ |
| $2^{26}\le x<2^{34}$ | 26 | $1/8$ | 16 | $K^8>x$ |
| $2^{34}\le x<2^{56}$ | 34 | $1/6$ | 18 | $K^6>x$ |
| $x\ge2^{56}$ | 56 | 0 | 32 | None |

For each polynomial row with $\kappa>0$ assume $K\le x^\kappa$. For $\kappa=0$ no restriction is imposed on $K$.

## 2. Local bounds

Use integer polynomials $P(Z,W)$ evaluated at $(-\eta x,-\eta y)$. For a record $(n,m,a,P)$ require the following for all nonzero terms of bidegree $(c,d)$ in the indicated expansions.

| Point | Required weights |
| --- | --- |
| $(0,0)$ | $5c+2d\ge n$ and $c+3d\ge m$ |
| $(1,1)$ and $(2,2)$ | $5c+2d\ge n$ and $2c+d\ge a$ |

We require $2n/5\le a\le n/2$. When $\kappa=0$ set $a=2n/5$ regardless of the stored third component. Define $u,v$ by $5u+2v=n$, $u+3v=m$, and check that both are nonnegative.

At the chosen endpoint $2/5\le s/r\le3$, so linear interpolation between the two slopes gives a valuation of at least $ur+vs$. At either neighbor a lower bound is
$$
 \frac a2 r-\left(\frac{5a}{2}-n\right)(r-2s)_+ .
$$
Indeed at $s/r=2/5$ and $1/2$ this gives $nr/5$ and $ar/2$, respectively. Beyond $1/2$ the latter still applies. These bounds hold termwise, hence for the polynomial value. Translations by $(1,1)$ and $(2,2)$ give exactly the two neighbors up to signs.

An odd prime never contributes twice. For even endpoints the elementary reciprocity argument of [THREE_RISES.md, Section 2](THREE_RISES.md) gives an endpoint with $r=s=1$ at 2. Otherwise the high endpoint changes sides, forcing $r\ge3,s=1$ somewhere, contrary to $2r\le5s$. We may drop the contribution at the valuation-one endpoint at a cost of at most $H=\max(a/2,u+v)$ in the exponent of 2.

Thus for a nonzero value, with $R=u+a-\kappa(5a/2-n)$,
$$
\begin{aligned}
 |P(-\eta x,-\eta y)|
 &\ge 2^{-H}x^u y^v ((x+\eta)(x+2\eta))^{a/2} K^{-(5a/2-n)}\\
 &\ge 2^{-H-a/1000}x^{R+Tv}.
\end{aligned}
$$
In the last band the power of $K$ is zero. In the others use the assumed bound on $K$. Also $2(2^{22}-2)^{1000}>(2^{22})^{1000}$.

## 3. Upper bounds and simultaneous zeros

At both ends of each interval in $T$, for every term $p_{cd}Z^cW^d$ the verifiers check
$$
 \Delta_{cd}=c-R+T(d-v)<0,\qquad
 \sum_{c,d}|p_{cd}|\,2^{B\Delta_{cd}+H+a/1000}<1.
$$
The first condition persists by linearity and the second by convexity. Since $x\ge2^B$, the triangle inequality forces the polynomial value to vanish.

A single witness is $Z-W$, impossible since $x<y$. For a pair remove common factors from the list
$$
 Z,\ Z-1,\ Z-2,\ W,\ W-1,\ W-2,\ Z-W,\ Z^3-W .
$$
For the last factor, $y=x^3$ would imply $\gcd(x+2\eta,y+2\eta)\mid6$ by reduction modulo $x+2\eta$. The fall bound forces this gcd to be at least $(x+2\eta)^{2/5}>6$ in the polynomial ranges. The other factors cannot vanish by size and distinctness. For each reduced pair the checks show that its resultant in $W$ is nonzero and has no integer root with $|Z|\ge3$.

### Interpolation details

The verifiers reconstruct a univariate resultant after removing guaranteed powers of $Z-z$ at $z=0,1,2$. Let the degrees in $W$ be $J,D$. Each determinant term selects $D$ coefficients of the first polynomial and $J$ of the second, with sum of their $W$-indices equal to $JD$. Taking maxima of $c+\lambda d$ for the two polynomials therefore gives a degree bound by multiplying by $D,J$ respectively, adding and subtracting $\lambda JD$. Minima give a lower bound on vanishing after translating to a Taylor point. Translation in $W$ preserves the resultant.

At the origin we speed up this lower bound. Let $b_P=\min(c+2d/5)$, $m_P=\min(c+3d)$, and similarly for $Q$. Set $e=\min(m_P-b_P,m_Q-b_Q)$. In addition to the baseline $b_P-2d/5$ or $b_Q-2d/5$, the entry of index $d$ contributes at least $\phi(d)=\max(0,e-13d/5)$. Sort the row shifts $0,\ldots,D-1$ and $0,\ldots,J-1$ together as $h_0,\ldots,h_{J+D-1}$. A lower bound on the extra order is $\sum_k\phi(k-h_k)$. Indeed a determinant permutation assigns columns to rows, and uncrossing an inversion cannot increase the sum of this convex function of column minus shift. This follows by comparing the two differences before and after the swap, which preserves their sum and reduces their separation. The checks were also run without this extra order.

After dividing out these guaranteed factors, one more evaluation than the remaining degree bound suffices. The two verifiers use different interpolation points and implementations, different Taylor expansions and different rational upper bounds on dyadic powers. They share the coefficient data and FLINT. No floating-point decision is needed for verification.

## 4. Finite endpoint sieve

For $n=\prod p^r$ put $f(n)=\prod p^{\lceil2r/5\rceil}$. The fall bound means that $f(n)$ divides the corresponding upper entry and hence divides the common gap.

For $x<2^{22}$ scan both orientations directly. In each other finite band with upper endpoint $H_0$, enumerate coprime $k,l\le\lfloor(H_0+1)^{1/5}\rfloor$. Use the Chinese remainder theorem on
$$
 x\equiv-\eta\bmod k^5,\qquad x\equiv-2\eta\bmod l^5 .
$$
Keep the part of the band with $x<(kl)^{1/\kappa}$ and discard duplications by requiring $k=k(x+\eta),l=k(x+2\eta)$. This covers the remaining cases in Section 1 since these two numbers are consecutive. The two orientations count ordered choices of the endpoint, not distinct centers.

For each candidate put
$$
 L=f(x+\eta)f(x+2\eta),\qquad m=L/\gcd(L,x),\qquad F=x^3/y .
$$
The two neighbors are coprime, so $L\mid y-x$. Multiplication by $F$ gives $m\mid F-x^2$. If $g=\gcd(x,y),a=x/g,b=y/g$ then $m\mid b-a$, since $g\mid x$ and $L\mid g(b-a)$. Also $b\mid g^2$ since $b\mid g^2a^3$ and $\gcd(a,b)=1$. Thus $b>m$, $a<x/\sqrt m$ and $a\le x/f(x)$. We require
$$
 0<F=\frac{a x^2}{b}
 <\min\left(x^2,\,
 (1+\lfloor x^2/m\rfloor)\min(1+\lfloor\sqrt{x^2/m}\rfloor,x/f(x))\right).
$$
If $m\ge x^2$ the inequality $g^2\ge b>m$ already rules out a solution. In the indicated progression test $F\mid x^3$, then test the support and fall conditions at all three positions. The [second sieve](audit_cube_sieve.cpp) instead uses neighbors in increasing order and the bound $F\le x^3/(x+\operatorname{lcm}(L,f(x)))$. It uses GMP for the progression and a modular exponent test for support.

Both runs give these counts after fixing the maximal fifth powers.

| $x$ range | Left endpoint | Right endpoint |
| --- | ---: | ---: |
| $[2,2^{22})$ | 4,194,302 | 4,194,300 |
| $[2^{22},2^{26})$ | 110,772 | 110,772 |
| $[2^{26},2^{34})$ | 186,309 | 186,300 |
| $[2^{34},2^{56})$ | 1,528,845 | 1,527,784 |

There are 12,039,384 candidate endpoint choices and no survivors. Together with the 83 intervals this proves the proposed endpoint result.

### Arithmetic and ranges

The [primary program](cube_sieve.cpp) uses unsigned 64-bit words and 128-bit intermediate products before GMP. The fifth powers are at most $2^{56}+1$ and their product is below $2^{113}$. Any cutoff power is stopped as soon as it reaches the band ceiling. For $x\ge4$, $m\ge (x-2)^{4/5}/2$ since $\gcd(L,x)\le2$. Thus $x^2/m<4x^{6/5}<2^{70}$, and the bound for $F$ fits in 128 bits. The two smallest possible $x$ are harmless by direct substitution. To test $F\mid x^3$, the primary code divides the remainder by its gcd with $x$ three times. It constructs the cube itself only with GMP.

For factoring, the trial primes run through the cube root. Once all remaining prime divisors exceed the cube root of the residual integer, that integer is 1, prime, a square of a prime, or the product of two distinct primes. Only the square requires a correction for $f$. Integer comparisons correct the floating-point square-root estimate. For odd trial primes the first program uses an inverse modulo $2^{64}$ to test divisibility. The unsigned product with the inverse is at most $\lfloor(2^{64}-1)/p\rfloor$ exactly when the original integer is a multiple of $p$. The second program uses ordinary division.

## 5. Center and small-height strengthening

For $N-1\ge2^{27}$ use the [center proof](THREE_RISES.md) and its 11 intervals. For $3\le N\le2^{27}$ set $x=N,y=M$ in the progression test of Section 4 with $L=\operatorname{lcm}(f(N-1),f(N+1))$. This is the product of the two forced divisors divided by 2 for odd $N$, with no division for even $N$. Skip $F=1$ since $M=N^3$ is impossible. Indeed $N^2+N+1$ and $N^2-N+1$ would have only prime factor 3 by matching at the corresponding endpoints. This requires 3 in both $N-1$ and $N+1$. The search of all 134,217,726 centers leaves no survivors.

For the additional endpoint bound in this small range suppose $3<L_i\le10/3$. Put $C(x)=\prod_{p^r\parallel x}p^{\lfloor r/3\rfloor}$. Necessarily $C(x)>1$ and $y\mid x^3 C(x)$. Use the same two-neighbor $L,m$ as in Section 4. Now
$$
 F'=\frac{x^3 C(x)}y\equiv x^2 C(x)\pmod m,\qquad
 0<F'\le\frac{x^3 C(x)}{x+\operatorname{lcm}(L,f(x))}.
$$
The primary program checks the 45,122,024 endpoint choices with nontrivial $C(x)$ for these centers. It tests 258 terms of the progression and four divisors, with no survivors. Here $x\le2^{27}+1$ and $x^3 C(x)<2^{91}$. These two small-center calculations use a sieve for $f(n)$ that starts at $n$ and removes a factor $p$ at each jump of $\lfloor3r/5\rfloor$. They are separate from the two endpoint runs in Section 4.

## 6. Reproduction

The [coefficient data](both_endpoints.json) contain four lists in increasing order of $B$. Each row gives the two endpoints of a closed interval in units of $10^{-4}$ and one or two records, with a null second entry for a single witness. A record is $[n,m,a,\text{terms}]$ with triples $[c,d,p_{cd}]$. The search used integer nullspaces and scaled lattice reduction. Verification only needs the certificates. Use Python 3 with python-flint and assertions enabled, and a 64-bit Linux C++17 toolchain with GMP and OpenMP. The primary sieve needs about 0.8 GiB for its largest tables.

~~~sh
python3 check_both_endpoints.py > /tmp/ep-polys.out
diff -u check_both_endpoints.log /tmp/ep-polys.out
python3 audit_both_endpoints.py > /tmp/ep-audit.out
diff -u audit_both_endpoints.log /tmp/ep-audit.out
g++ -O3 -std=c++17 -fopenmp cube_sieve.cpp -lgmpxx -lgmp -o /tmp/cube_sieve
OMP_NUM_THREADS=5 /tmp/cube_sieve > /tmp/ep-sieve.out
diff -u cube_sieve.log /tmp/ep-sieve.out
g++ -O3 -std=c++17 -fopenmp audit_cube_sieve.cpp -lgmpxx -lgmp -o /tmp/audit_cube_sieve
OMP_NUM_THREADS=5 /tmp/audit_cube_sieve > /tmp/ep-sieve2.out
diff -u audit_cube_sieve.log /tmp/ep-sieve2.out
python3 -c 'from fractions import Fraction as Q; import check_rises as c, audit_rises as a; c.verify("rise_center.json",Q(3),True); a.check("rise_center.json",Q(3),(-1,1))'
~~~

[Primary polynomial check](check_both_endpoints.py) · [Log](check_both_endpoints.log) · [Second polynomial check](audit_both_endpoints.py) · [Log](audit_both_endpoints.log) · [Primary sieve log](cube_sieve.log) · [Second sieve log](audit_cube_sieve.log)

The result leaves open a rise in $(3,10/3]$ at one endpoint for $N>2^{27}$, the possibility of larger rises at all three positions, and arbitrary falls. No solution of #850 is claimed.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
