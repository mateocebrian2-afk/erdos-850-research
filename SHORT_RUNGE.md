# Two exclusions in the two-prime loss case of Erdős #850

Mateo Cebrián Fraile · 24 December 2026 · Proposed computer-assisted proof for independent review

Let $x<y$ be positive integers with matching prime supports term by term at offsets $0,1,2$. Assume $x\mid y$, $x+2\mid y+2$, $x+1\nmid y+1$, and $K=(y-x)/\operatorname{lcm}(x,x+2)$ odd with exactly two distinct prime factors.

**Proposed results.** In the reduced notation of [PR 30](FINITE_LOSS.md),
$$
 \boxed{W\ge650,\qquad 1\le\nu_2(T)=\nu_2(R)\le51.}
$$
The second exclusion holds for every $W$. A shorter auxiliary-polynomial argument also gives $\log\log(y+1)<570020$ using the upper bound on $W$ from PR 30. These results leave both existence in this family and the full problem open.

## 1. Analytic inputs

Write $m=x+1$, $n=y+1$. We use the loss reduction in [PR 25, Sections 1–2](TWO_ODD_POWERS.md) and [PR 26, Sections 1–3](LOSS_ORDERS.md). For powers $A\ge7,B\ge3$ of distinct odd primes,
$$
 K=A^aB^b,\quad m=KB^R,\quad n=KA^T,\quad 2A^T=m^2+2B^R-1.
$$
Here $T>6a$, $\gcd(a,T)=\gcd(b,R)=1$, $s=\nu_2(T)=\nu_2(R)\ge1$. Put
$$
 h=\gcd(T,R),\quad i=T/h,\quad j=R/h,\quad
 W=hij+aj+3bi,\quad\beta=bi,\quad v=b+R .
$$
Thus $a,b,i,j$ are odd, $W$ is even and $T,v\le W<3Tv/h$.

For $\epsilon=\pm1$ set $C_\epsilon=(n-\epsilon)/(m-\epsilon)=1+K(m+\epsilon)/2$, $D_\epsilon=\gcd(C_\epsilon,m-\epsilon)$. By [PR 28, Section 1](PAIRED_ROOTS.md), each $C_\epsilon/D_\epsilon>m/3$. For odd primes $\ell\mid C_\epsilon$ put
$$
 k=\nu_\ell(C_\epsilon)-\nu_\ell(m-\epsilon)-\nu_\ell(W).
$$
The product of $\ell^k$ over $k>0$ on **each** side exceeds $m/(3W)$. By [PR 27, Section 2](LOSS_LIFT.md) each such prime satisfies
$$
 \ell\mid W,\quad \ell\nmid ij,\quad 2^{s+1}\mid\ell-1,\qquad
 \nu_\ell(m-\epsilon)=\nu_\ell(W)-\nu_\ell(\beta)>\nu_\ell(h). \tag{1}
$$
The two quotients $C_1,C_{-1}$ are coprime.

## 2. A smaller Runge height bound

Use the notation of [PR 28, Section 3](PAIRED_ROOTS.md#3-an-effective-upper-bound-from-the-integer-equation), changing the dimension and coefficient counts below. Write
$$
 X=A^2,\quad Y=B^2,\quad t=T/2,\quad r=R/2,\quad d=t-a.
$$
The equation $2X^t-X^a Y^v-2Y^r+1=0$ has $t>3a$, $v>2r\ge2$. Let $b_2(x)=\lceil\log_2 x\rceil$ and set
$$
\begin{aligned}
 L_0&=v\lceil t/a\rceil,\quad k_*=\lfloor L_0d/(tv-rd)\rfloor,\\
 N&=\sum_{j=d}^{t-1}(L_0+1-\lceil jv/d\rceil),\quad
 D=\sum_{\rho=0}^{d-1}\lfloor\rho v/d\rfloor,\\
 C&=4+k_*(2b_2(d)+9),\quad E=2+b_2(N)+C,\\
 P&=1+\lfloor DE/(N-D)\rfloor,\quad Q=P+b_2(N)+C,\\
 H_1&=d(Q+6(k_*+1)+5+b_2(k_*+2)),\\
 H_2&=2+2t b_2(2t)+3L_0+tQ,\qquad H=\max(H_1,H_2).
\end{aligned}
$$
**Claim.** $Y\le2^H$. The idea is to eliminate positions with nonnegative powers of $Y$ by substitution before the pigeonhole step.

Take the original monomials $X^jY^l$ with $0\le j<t$, $l\ge0$, $l+jv/d\le L_0$. Call the $N$ monomials with $j\ge d$ free. For $\xi=(Y^v/2)^{1/d}$ use the expansion in PR 28, Sections 3.2–3.3. An input monomial at index $k$ contributes
$$
 c_{jk}2^{-q}\xi^\rho Y^{l-vk+vq}(2Y^r-1)^k,\qquad
 j-ak=qd+\rho,\quad 0\le\rho<d.
$$
The positions $(\rho,b)$ representing $\xi^\rho Y^b$ have weight $\rho v/d+b$ at most the input weight minus $k\lambda$, where $\lambda=tv/d-r>0$. Absolute coefficient sum per input at index $k$ is at most $4\cdot64^k$. Also $d^{2k}c_{jk}$ is integral. For $j<d$ the index-zero contribution is exactly $(j,l)$ with coefficient 1.

Start separately from each free monomial. Cancel every position of nonnegative weight with $b\ge0$ in descending order of weight by subtracting the required multiple of $X^\rho Y^b$. This monomial is available and all its other contributions have smaller weight. Sorting ties arbitrarily works. There remain at most $D$ positions of nonnegative weight with $b<0$. The number of eliminated positions plus $D$ is at most $d(L_0+1)$ by counting integral $b$ for each $\rho$. Therefore $N-D\ge tv/36$ by the original dimension estimate in Section 3.3 of PR 28. Moreover $D<dv/2$, so $D/(N-D)<18$.

**Size of each column.** Follow a contribution along a sequence of substitutions. The first index may be zero and every later index is positive. Their sum $k$ is at most $k_*$ when reaching a position of nonnegative weight. Along this sequence only the first step can have $q>0$, and then $q=1$. Hence multiplying by $2d^{2k_*}$ clears every denominator, including those of the substituted monomials. Each visited position is either paid for once as a substitution or kept as a residual coefficient. By the triangle inequality the sums of absolute contributions by total index are bounded coefficientwise by
$$
 \frac{\sum_{k\ge0}4(64z)^k}{1-\sum_{k\ge1}4(64z)^k}
 =\frac4{1-320z}.
$$
Including the original monomial, the combined coefficient 1-norm of the scaled polynomial and its nonnegative residual positions is at most
$$
 2d^{2k_*}\left(1+4\sum_{k=0}^{k_*}320^k\right)\le 2^C.
$$

Map all vectors in $\{0,\ldots,2^P-1\}^N$ to the $D$ residual coordinates. Each output coordinate has at most $2N2^{C+P}+1\le2^{E+P}$ possible values. Since $NP>D(E+P)$, subtraction gives a nonzero polynomial $G$ of coefficient 1-norm at most $2^Q$ with all nonnegative positions cancelled. Nonvanishing follows from the distinct free monomials, which substitutions never introduce.

For $Y>2^H$, the remaining weights through $k_*$ are at most $-1/d$. Later weights are at most $-1/d-(k-k_*-1)\lambda$ by the weight grid. As in PR 28, Section 3.4, summing the absolutely convergent expansion now gives
$$
 |G(X,Y)|\le 4\cdot2^Q Y^{-1/d}
 ((k_*+1)2^{6k_*}+2\cdot2^{6(k_*+1)})<1.
$$
Thus $G(X,Y)=0$. Irreducibility from PR 28, Section 3.1 and $\deg_XG<t$ give a nonzero resultant in $Y$ with coefficient 1-norm bounded by $(2t)^{2t}6^{L_0}2^{tQ}$. Its root bound contradicts $Y>2^{H_2}$.

**Uniform consequence.** Write $u=\log W$ and $L=\log m$. We have $W\ge130$ by PR 26. Then $L_0\le vt$, $k_*\le2t\le W$, $N\le2W^3$, $b_2(d)\le2u$, and all the ceiling logarithms are at most $6u$. In particular $C\le7Wu$, $E\le8Wu$, $P\le145Wu$, $Q\le154Wu$ and $H\le200W^2u$. Since $X^d<Y^v$ and $m^2=X^aY^v<Y^{vt/d}$,
$$
 L\le 200W^3u. \tag{2}
$$
The previous argument cost an extra factor of $W$. Using $\log W<190000$ from [PR 30, Section 6](FINITE_LOSS.md) and $n<m^3$ gives the stated bound on $\log\log n$. The two exclusions below do not need that numerical upper cutoff.

## 3. Excluding $W<650$

Suppose $W<650$. Since $m>A^{T/2}\ge7^4>3W$, (1) requires a different prime on each side. Every even $W$ in this interval with two prime divisors congruent to 1 modulo 4 has exactly two such primes, each of valuation one, as seen by enumeration. Both must satisfy (1). In particular $hijb$ is coprime to both, and $s=1$ because at least one of the primes is 5 modulo 8. The only possible values and tuple counts after these tests are

| $W$ | 130 | 170 | 260 | 290 | 340 | 370 | 390 | 410 | 442 | 510 | 520 | 530 | 580 | 610 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Tuples | 28 | 49 | 106 | 147 | 188 | 243 | 211 | 301 | 433 | 383 | 435 | 511 | 588 | 678 |

Use $p=17$ at $W=442$ and $p=5$ elsewhere. This prime is forced, with $p^k>m/(3W)$ on its side. We give details of the generalization of [PR 28, Section 4](PAIRED_ROOTS.md#4-excluding-w260).

If $m>3Wp^N$ then $k>N$. With $z=-\epsilon K-1$ the local assertion of [PR 27](LOSS_LIFT.md) gives
$$
 F(z)=(1+z)^{W-\beta}-(1-z)^\beta\equiv0\bmod p^{N+2},\qquad
 B^R(1+z)^2+1-z\equiv0\bmod p^N.
$$
Here $z/p$ is a unit. The nonzero root of $F(pu)/p^2\bmod p$ is $u=-(W/p)/\beta$, simple since the polynomial reduces to $(W/p)u+\beta u^2$. The second equation has exactly two simple roots modulo $p$ since $\gcd(R,p-1)=2$ and $p\nmid R$. They are $\pm2$ for 5 and $\pm4$ for 17, since $R\equiv2\bmod4$. All these roots lift uniquely. With $B_N$ the least nonnegative representative lifting the positive choice and $l_N=\min(B_N,p^N-B_N)$, we have $B\ge l_N$.

The [audit](audit_short.py) starts from a strict lower bound $m>\max(7^{T/2},7^a3^v)$. At every precision $N=1,\ldots,32$ it updates this lower bound with $l_N^v$ only if the existing bound is at least $3Wp^N$. It tries all digits of the two equations and checks uniqueness. Every tuple reaches $m>3Wp^{64}$.

From 64 onwards double $N$, capping the last step at
$$
 N_* = 16+\lceil H/c\rceil,\qquad c=4\ (p=5),\quad c=8\ (p=17).
$$
Two programs check $l_N\ge p^{N-16}$ at each such step. This implies $m>p^{v(N-16)}>3Wp^{2N}$ since $v\ge3$ and $p^{16}>3W$. At $N_*$ it implies $Y=B^2\ge p^{2(N_*-16)}>2^H$ since $p^2>2^c$, a contradiction.

The [first implementation](short_lift.cpp) applies Newton steps to the displayed equations. For the normalized derivative it uses $F'(pu)/p$. Each stored inverse is corrected by $x\mapsto x(2-cx)$ for the current derivative $c$ before it is used at the old precision. The [second implementation](audit_short_lift.cpp) uses $y=-z/(1+z)$ and the equivalent system
$$
 (1+y)^{W-2\beta}(1+2y)^\beta=1,\qquad B^R=-(1+y)(1+2y).
$$
It updates the inverses after the step using the derivative identities of PR 28 and verifies both equations at the final precision. The programs use the full residues for the inequalities. They compare the final residues only modulo $1000000007$, together with the precision counts and all input columns.

The [first enumeration](short_bounds.py) loops over $W,h,i,j,a$ and solves for $b$. The audit enumerates $T,R,a,b$ independently and uses a floor-sum identity for $D$. Both lifts agree on the reported fields for all 4,301 tuples, with 41,489 precision checks per implementation, maximum $H=10862034$ and maximum $N_*=2715525$. This includes the 77 previously excluded tuples at 130 and 170. The remaining 4,224 extend the exclusion. No earlier numerical exclusions were used.

## 4. A restriction on the common power of two at every height

Suppose $s\ge52$. Use the separation of primes in [PR 30, Sections 2–3](FINITE_LOSS.md). In
$$
 \frac{C_1}{C_{-1}}=1+\Lambda=\frac{D_1}{D_{-1}}\prod_{\ell\in S}\ell^{e_\ell},
 \qquad 0<\Lambda<3/m,
$$
the set $S$ comprises the primes of the two excess quotients $C_\epsilon/D_\epsilon$. Thus $f=|S|\ge2$ by coprimality and the lower bounds in Section 1. Each $\ell$ divides $W$ and satisfies $\ell\equiv1\bmod 2^{s+1}$ because $A^T\equiv-1\bmod\ell$. In particular
$$
 u=\log W>36f,\qquad L=\log m>(T/2)\log7.
$$

**Use each sign separately.** Work modulo $D_\epsilon$ up to sign. We have $A^T\equiv B^R\equiv-1$ and $A^aB^b\equiv-\epsilon$ there by the endpoint formulas (its 2-part divides 2). Thus the subgroup generated by $A,B$ in the unit group modulo signs has size at most $h$. Indeed it is an image of $(\mathbb Z/T\mathbb Z\times\mathbb Z/R\mathbb Z)/\langle(a,b)\rangle$, of order $h$ by coprimality. With $U=\log A,V=\log B$ use the rectangle of PR 30 with exponents $0\le c\le\sqrt{hV/U}$ and $0\le d\le\sqrt{hU/V}$, now applied to $A^cB^d$. Two distinct integers in it agree up to sign, so their sum or nonzero difference is divisible by $D_\epsilon$. This gives
$$
 \log D_\epsilon\le\log 2+2\sqrt{hUV}<5L/\sqrt W
$$
since $TU<2L,vV<L,W<3Tv/h$ and $L/\sqrt W>\sqrt{hUV/6}$ with $h\ge2^{52}$. This bounds the rational height of $D_1/D_{-1}$.

Apply [Matveev as stated in Luca–Oyono, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3) as in PR 30, Section 5 with $t_0=f+1$, exponent bound $3Lt_0$ and $-\log\Lambda>0.99L$. Since $1.4\cdot30^4\cdot5/0.99<6\cdot10^6$, the arithmetic-geometric mean inequality for the $f$ prime logarithms gives
$$
 e^{u/2}<6\cdot10^6 (f+1)^{4.5}\big(1+\log(3Lt_0)\big)(30u/f)^f. \tag{3}
$$

* For $f=2$, each prime is $1+k2^{53}$. Of $k=1,\ldots,50$, every value except 20 is excluded by a Fermat witness among bases 2 through 19. Therefore $W\ge 2(1+20\cdot2^{53})(1+51\cdot2^{53})>e^{81}$. By (2), $1+\log(3Lt_0)\le 1+\log(1800u)+3u<3.4u$ from $u=81$ onwards. The right side in (3) is below $6\cdot10^6\cdot141\cdot3.4\cdot225u^3$. This is less than $e^{u/2}$ at 81, and $e^{u/2}/u^3$ increases thereafter.
* For $f\ge3$, (2) and $t_0\le u$ give $1+\log(3Lt_0)<4u$ from $u=108$ onwards. Replacing the exponent 4.5 by 5, the resulting right side divided by $e^{u/2}$ decreases in $u\ge36f$ since $(f+1)/u<1/2$. At $u=36f$ the ratio is bounded by
$$
 6\cdot10^6(f+1)^5\cdot144f\cdot1080^f e^{-18f}.
$$
This is below 1 at $f=3$ and the ratio of successive values is at most $(5/4)^5(4/3)1080e^{-18}<1$.

This contradicts (3) in both cases. The [rational checks](short_dyadic.py) use 300 terms after the constant of the exponential series with a geometric remainder bound. They require no primality assumption on the lone surviving multiplier. This proves $s\le51$ independently of Section 3 and of the numerical upper bound of PR 30.

## 5. Reproduction and limits

Use Python 3.9 or later and 64-bit C++17 with GMP. Keep assertions enabled. Both large runs may also be sharded by row and restored to the input order.

~~~sh
python3 short_series.py
python3 short_dyadic.py
python3 short_bounds.py > short.in
g++ -std=c++17 -O3 -Wall -Wextra short_lift.cpp -o first -lgmpxx -lgmp
g++ -std=c++17 -O3 -Wall -Wextra audit_short_lift.cpp -o second -lgmpxx -lgmp
./first < short.in > first.log
./second < short.in > second.log
python3 audit_short.py short.in first.log second.log | diff -u short_lift.log -
~~~

The [compact log](short_lift.log) records hashes and counts. The [small series tests](short_series.py) check triangular substitution on 347 columns in six examples. The implementations share the analytic reductions. Independent review should focus on the scaling along substitution paths, the link from the two individual quotient bounds to the chosen precision and the variable number of logarithms in (3).

The next possible value, $650=2\cdot5^2\cdot13$, needs a separate treatment of the valuation at 5 or a lift at 13 with potentially more roots. No claim is made that any surviving exponent tuple is realized by a pair.
