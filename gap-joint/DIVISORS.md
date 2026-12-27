# Exact doubling in each nontrivial cyclotomic factor

27 December 2026 · Proposed partial results on Erdős #850

## 1. Scope and conclusions

Let $M>N\ge3$ be integer centers with $X_h=N+h$ and $Y_h=M+h$ having the same prime divisors at $h=-1,0,1$. Take consecutive shifts $i<j$ and let $k$ be the remaining shift. Write
$$
\begin{gathered}
F_h=Y_h/\gcd(Y_h,X_h^2),\quad Z=F_iF_j,\quad
x=\log M,\quad y=\log x,\quad H=y^2/\log y,\\
B_h=\prod_{\substack{p\mid Y_h\\\nu_p(Y_h)=2\nu_p(X_h)}} p.
\end{gathered}
$$
Consider the hypothetical limiting regime of [PR 108](https://github.com/mateocebrian2-afk/erdos-850-research/blob/fa95217009dd5d799b38ce21c12af7d1f4a1c7ef/gap-balance/README.md)
$$
\frac{\log Z}H\to\ell=\frac{b(1+b)}{3(1+2b)},\qquad
s=\frac{1+b}{1+2b},\qquad P=\frac{(1-s)^2}{2},\qquad
I=\frac{1+(2s-1)^2}2,\qquad \delta=2\ell-2P.
$$
All results inherit the analytic inputs in that note, with $b=3/8$ using Pastén's earlier product theorem and $b=3/5$ additionally requiring the [proposed $5/3$ step](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md). For $D=\operatorname{sf}(Y_iY_j)$ let $\varepsilon>1$ be the least totally positive unit at the indicated real embedding in the full integer ring of $\mathbb Q(\sqrt D)$. Write
$$
Y_i+Y_j+2\sqrt{Y_iY_j}=\varepsilon^r,\qquad L=\#\{d:d\mid r,\ d>0\}.
$$
By [PR 104, §5](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md), $r$ is eventually odd and $\log r=o(y)$. Sections 1–5 concern $r>1$. Section 6 also applies to $r=1$ and bounds the divisor count of parts of the lower index if the exactly doubled powers are small.

**A. Exact doubling in each order.** Let $\sigma_i=1,\sigma_j=-1$. For every $d>1$ dividing $r$, let $\mathcal B_{h,d}$ consist of the primes $p\ge5$ of $B_h$ for which $\sigma_h\varepsilon$ has order $d$ in the residue field at a place above $p$. This is independent of the place since conjugation inverts $\sigma_h\varepsilon$. Set
$$
B_{h,d}=\prod_{p\in\mathcal B_{h,d}}p,\qquad
J_{h,d}=\prod_{p\in\mathcal B_{h,d}}p^{\nu_p(Y_h)}.
$$
For either sign and uniformly over such $d$ we obtain
$$
\boxed{\log J_{h,d}=x^{1-o(1)},\qquad
\log B_{h,d}\ge (P/2-o(1))H.} \tag{1}
$$
The first conclusion holds even after deleting any primes whose total $\sum \log(2\log p)$ is $o(y)$. In particular, if the full exactly doubled powers at even one shift $h=i,j$ have log product at most $x^{1-\eta}$ for fixed $\eta>0$, then eventually $r=1$. The neighboring exponents $2\nu_p(X_h)\pm1$ cannot provide the contribution in (1).

When $\log B_{h,d}=O(H)$, for any fixed $0\le\lambda<1-s$ at least
$$
\left(\frac{1-s-\lambda}{2}-o(1)\right)\frac{y}{\log y}
$$
primes of $\mathcal B_{h,d}$ have $p>x^\lambda$ and $\nu_p(Y_h)>x^{s+\lambda}$. All satisfy $d\mid p-(D/p)$, with the Legendre symbol. In the split case the residue order divides $p-1$, while in the inert case the norm-one group has order $p+1$. The primes here are unramified by even upper valuation and coprimality of the consecutive entries.

**B. Dependence on the divisor count.** Uniformly for $L\ge2$,
$$
\boxed{
\begin{aligned}
\log B_h/H&\ge b(I+L/4)-\delta-P/2-o(L)\quad(h=i,j),\\
\log(B_iB_j)/H&\ge b(2I+L/2)-2\ell-o(L).
\end{aligned}} \tag{2}
$$
In particular a bounded $\log B_h/H$ at just one shift forces a bounded number of divisors of $r$. The joint bound in (2) specializes as follows.

| $b$ | $L=2$ | $L=3$ | $L=4$ |
|---|---:|---:|---:|
| $3/8$ | $265/392$ | $677/784$ | $103/98$ |
| $3/5$ | $125/121$ | $1613/1210$ | $988/605$ |

The $L=2$ joint estimate agrees with [PR 107, §5 of the doubling note](https://github.com/mateocebrian2-afk/erdos-850-research/blob/edc7bc0c971793d99b18af979b90fa2e459d7353/gap-orbits/DOUBLING.md). The order-by-order conclusion also applies in that case. No assertion is made that any of these limiting sequences exist.

## 2. A factorization and its high primes

Let $\Phi_d$ be the $d$th cyclotomic polynomial, $a_d=\varphi(d)$, and set
$$
C_{h,d}=\varepsilon^{-a_d}\Phi_d(\sigma_h\varepsilon)^2
\quad(d\mid r),\qquad 4Y_h=\prod_{d\mid r}C_{h,d}. \tag{3}
$$
The product follows from oddness of $r$. The factor at 1 is $\operatorname{Tr}(\varepsilon)-2\sigma_h$. Every other factor is the square of a rational integer by reciprocity of $\Phi_d$, evenness of $a_d$, and integrality of $\varepsilon$ and its inverse. Each is positive and
$$
C_{h,d}=\varepsilon^{a_d}\big(1+O(a_d/\varepsilon)\big),\qquad
\log\varepsilon=(x+O(1))/r
$$
uniformly, using the complex roots of unity of $\Phi_d$.

Fix $p\ge5$, normalize $\nu_{\mathfrak p}(p)=1$ at any place above $p$ and let $e$ be the residue order of $u=\sigma_h\varepsilon$. If $\nu_{\mathfrak p}(\Phi_d(u))>0$, then $d=e p^j$ for $j\ge0$, with valuation exactly 1 for $j>0$. Indeed the valuation of $u^a-1$ is zero for $e\nmid a$ and otherwise equals
$$
\nu_{\mathfrak p}(u^e-1)+\nu_p(a/e)
$$
by binomial lifting, since the initial positive valuation is at least $1/2>1/(p-1)$. The asserted list follows by factoring $u^a-1$ over its divisors, or by Möbius inversion. Thus a prime at which $C_{h,d}$ has exponent greater than 2 has order exactly $d$. Such prime lists are disjoint for distinct divisors. When $d>1$ the prime is unramified, since at a ramified prime the norm-one unit reduces to $\pm1$ and $d$ is odd.

## 3. Real estimates for the factors

Use $n=X_k$, $m=Y_k$ and, for $0<u<1$, the normalized counts
$$
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>x^u\}.
$$
For any distinct divisors $d,e$ of $r$, and for either sign, compare the rational ratios
$$
C_{h,d}^{a_e}/C_{h,e}^{a_d},\qquad C_{h,d}^{r}/(4m)^{a_d}. \tag{4}
$$
Both differ from 1 by $O(r^2/\varepsilon)$ since $4m=\varepsilon^r+6k+\varepsilon^{-r}$. Neither equals 1 for large $M$. Indeed, clearing the common power of $\varepsilon$, the two polynomials to compare are powers of the distinct cyclotomic factors in the first case, and powers of $\Phi_d(\sigma_h X)$ and $X^{2r}+6kX^r+1$ in the second. The roots are disjoint in each comparison as the latter polynomial has no roots on the unit circle. Each difference is thus a nonzero integer polynomial. Its coefficients are bounded by $\exp(O(r^2))$ by the product of coefficient sums, using $\|\Phi_d\|_1\le2^{a_d}$. Its roots have modulus at most $1+\exp(O(r^2))$ by the elementary polynomial root bound. But $\log\varepsilon\gg x/r\gg r^2$ with the ratio tending to infinity.

For the first ratio, when the two factors have log radicals $O(H)$, the real threshold argument yields
$$
\liminf(f_{C_{h,d}}(u)+f_{C_{h,e}}(u))\ge1-u. \tag{5}
$$
For the second, count only the primes of $C_{h,d}$ outside some discarded full powers of log product at most $x^{\xi+o(1)}$, also omitting primes of total $\sum\log(2\log p)=o(y)$. If the remaining factor $C'$ has log radical $O(H)$ then
$$
\liminf(f_{C'}(u)+f_m(u))\ge1-u\qquad(\xi<u<1). \tag{6}
$$
Here and below each limit permits the divisors to vary. To check the threshold argument, use [Pastén, Theorem 2.1(i)](https://arxiv.org/pdf/2312.03566#page=3) on (4). The negative log distance to 1 is at least $\exp((1-o(1))y)$ and the ratio has logarithmic height $O(rx)$. Keep the $l$ primes above threshold in the union as individual generators. Include the exceptional primes of total weight $o(y)$ separately, as in PR 108, (10). Their count is $o(y)$. Combine all other powers, including the discarded product of log size at most $x^{\xi+o(1)}$, into one generator of height $O(r H x^u)$, omitting it if trivial. The primes counted in the union have total log $O(H)$, using $\log\operatorname{rad}(m)=O(H)$ by matching. Taking logs and using arithmetic-geometric mean gives
$$
(1-u-o(1))y\le l\log(KH/l)+O(\log y).
$$
Here $\log r=o(y)$, $K$ is fixed, and the term for $l=0$ is zero. This proves both estimates as in PR 108. The error for fixed $u$ is uniform over all pairs with a common constant in the radical bounds, also by choosing a worst pair in each configuration.

## 4. A separate set of doubled primes for each divisor

By [PR 108, §2 of the tails argument](https://github.com/mateocebrian2-afk/erdos-850-research/blob/fa95217009dd5d799b38ce21c12af7d1f4a1c7ef/gap-balance/TAILS.md), at our limit
$$
f_m(u)\to(1-u)/2\quad(s<u<1),\qquad
\nu_p(Y_h)\le p x^{s+o(1)}
$$
uniformly in $p$ for the second estimate. With $c_h=g_h/\gcd(g_h,Y_h/g_h)$ and $g_h=\gcd(X_h,Y_h)$, the primes of exponent at least two in $Zc_ic_j$ have total log $o(H)$.

Fix $d>1$ dividing $r$. For $p\ge5$ of exponent $w'>x^u$ in $C_{h,d}$ with $u>0$ fixed, §2 gives exact order $d$ and $w=\nu_p(Y_h)$ even. We have $v=\nu_p(X_h)\le w$ eventually, since otherwise $\nu_p(c_h)=w$ contradicts $\log c_h=O(H)$. Thus if $p\notin\mathcal B_{h,d}$,
$$
\nu_p(Z c_i c_j)=|w-2v|\ge2.
$$
For fixed $u>s$, these primes have $\log p\ge (u-s-o(1))y$ by the bound on $w$. Hence their normalized count is $o(1)$. The entire radical outside $\mathcal B_{h,d}$ in $C_{h,d}$ has log size $O(H)$, because all non-doubled primes divide $Z c_i c_j$, and doubled primes of other orders in this factor must divide $r$ by §2, apart from 2 and 3.

If the log of $J_{h,d}$ after the allowed deletion were at most $x^{\xi+o(1)}$ for some $\xi<1$, use (6) on $C_{h,d}$ with all primes in $\mathcal B_{h,d}$ omitted, treating the deleted set separately. The discarded part of the factor away from 2 and 3 divides the remaining $J_{h,d}$ by (3). For $u>\max(s,\xi)$ the resulting lower bound $(1-u)/2$ on the retained count contradicts the preceding $o(1)$. This proves the first assertion of (1).

If $\log B_{h,d}=O(H)$, keep this entire factor in (6). The normalized lower count of primes in $\mathcal B_{h,d}$ above the threshold in $C_{h,d}$ is at least $(1-u)/2$ for $u>s$. Taking $u=s+\lambda+\eta$ and then $\eta\downarrow0$ gives the asserted count with a lower bound on $p$. Integrating from $s+\eta$ to 1 costs at most $\log B_{h,d}/H$, since $(\log w'-(s+\eta)y)_+\le\log p$ eventually. Fatou and $\eta\downarrow0$ give $P/2$. This proves the second assertion of (1) by subsequences, as an unbounded quotient tending to infinity is harmless.

## 5. Counting all divisors at once

For $h=i,j$ put $W_h=ZX_h^2/Y_h$ and $G(u)=\max(1-u,2s-2u)$. The earlier mixed real and local estimates give $\liminf(f_n+f_{W_h})\ge G$ pointwise, using the local transfers from $m$ to both entries. Also $\int_0^1G=I$. We recall the primitive equation used in [PR 106, §6](https://github.com/mateocebrian2-afk/erdos-850-research/blob/be18504b4c7d152728daa6a4ab72283313d0a702/gap-primitive/README.md)
$$
n+(h-k)=X_h .
$$
Order the positive terms and divide by their common gcd, at most 2. Its radical is at most $2g_k\operatorname{rad}(Y_h)$. For any fixed $\eta>0$, the valuation product inequality gives
$$
\frac{\log(2g_k\operatorname{rad}(Y_h))}{H}
\ge (b-o(1))\int_\eta^1(f_n+f_{W_h}+f_{Y_h})\,du-o(1). \tag{7}
$$
This version holds even for an unbounded left side. Indeed high primes at $u+\eta$ in the three entries occur separately in the primitive equation at $u$, apart from 2. Use $2\nu_p(X_h)=\nu_p(W_h)+\nu_p(Y_h)-\nu_p(Z)$ and the disjointness of high primes in $W_h,Y_h$ as in PR 108, §5. The number of primes tends to infinity by the mixed estimate and the logarithm of the largest exponent is $O(y)=o(H)$, as required for the proposed $5/3$ input.

If $L$ is bounded, pass to a subsequence on which it is fixed. For the individual assertion we can assume $\log B_h=O(H)$, so every factor in (3) has log radical $O(H)$. Sum (5) over pairs of divisors, using disjointness of the high prime lists apart from 2 and 3. This yields
$$
\liminf f_{Y_h}(u)\ge L(1-u)/2.
$$
Letting $\eta\downarrow0$ after Fatou in (7) gives a lower bound $b(I+L/4)$. On the other hand
$$
\operatorname{rad}(Y_h)=B_h\operatorname{rad}(F_hc_h),\qquad
\log(g_k)/H\to P,\qquad
\log(Z c_ic_j)/H\to\delta .
$$
The opposite $c_{h'}$ has normalized log lower limit at least $P/2$ by PR 104, §5. This proves the individual assertion. For the joint assertion sum (7) over both shifts, now assuming $\log(B_iB_j)=O(H)$, and use $2P+\delta=2\ell$.

If $L\to\infty$ we need only show $\liminf\log B_h/(LH)\ge b/4$ at each shift. We can assume $\log B_h\le C L H$ with fixed $C$. The sum of log radicals of the $L$ factors is at most
$$
\log\operatorname{rad}(Y_h)+O(1)+L\log(6r)=O(LH),
$$
since a prime outside $6r$ cannot occur in two different factors by §2. For fixed $0<\rho<1$ omit at most $\rho L$ factors with log radical greater than $C' H/\rho$ for a sufficiently large fixed $C'$. For every fixed $u>0$, (5) holds uniformly on the retained pairs. Summing and omitting 2 and 3 from each count gives
$$
\liminf f_{Y_h}(u)/L\ge(1-\rho)(1-u)/2 .
$$
Dividing (7) by $L$, applying Fatou and letting $\eta,\rho\downarrow0$ proves the claim. This completes (2).

The proof uses high multiplicities in the third position to control each separate order, even when the remaining upper radical is unrestricted. It leaves the upper index $r=1$ open.

## 6. A restriction on the lower index, including when the upper index is one

Define $r_X$ by replacing both $Y$ entries in the unit of §1 by $X$ and using the least unit of the resulting field. Let $a$ be any odd divisor of $r_X$ with $\log a=o(y)$, allowing $a=1$. Put $L_X=\#\{d:d\mid a,\ d>0\}$. If
$$
\log\left(\prod_{h=i,j}\prod_{p\mid B_h} p^{\nu_p(Y_h)}\right)\le x^{s+o(1)},
$$
then
$$
\boxed{L_X\le\lfloor\delta/P\rfloor=
\begin{cases}
6& b=3/8,\\
5& b=3/5
\end{cases}
\quad\text{eventually}.} \tag{8}
$$
This bounds the divisor count of the indicated part of the index. It does not bound the size of one large prime divisor.

To see this, use $\eta=\varepsilon_X^{r_X/a}$ in place of $\varepsilon$ in (3), with $a$ in place of $r$. Write $C^X_{h,d}$ for the factors of $4X_h$. The same disjointness and ratio arguments hold, using $4n=\eta^a+6k+\eta^{-a}$ and $\log\eta=(x+O(H))/a$. The latter follows from $\log n=x+O(H)$ in PR 104. Discard in each factor all primes dividing $B_h$. Their full product in this factor has log size at most $x^{s+o(1)}+O(1)$ by the hypothesis and exact doubling. Every remaining prime apart from 2 divides $F_h c_h$ by matching. Thus (6) applies with $n$ instead of $m$ and $\xi=s$. For every fixed $u>s$ the retained count has normalized lower limit at least $(1-u)/2$ since $f_n(u)\to(1-u)/2$ by PR 108.

Uniformly $\nu_p(X_h)\le p x^{s+o(1)}$, by $2\nu_p(X_h)=\nu_p(W_h)+\nu_p(Y_h)-\nu_p(Z)$ and the bounds of PR 108, (3) of its tails note. Consequently each retained high list requires at least $(P/2-o(1))H$ in prime logs, by integration from $s+\eta_0$ and then $\eta_0\downarrow0$, as in §4. These lists outside 2 and 3 are disjoint by §2 and the coprimality of $X_i,X_j$. Were $L_X\ge\lfloor\delta/P\rfloor+1$ infinitely often, choose that many divisors on the subsequence and use both signs. The required log sum would exceed $\log(Z c_i c_j)=(\delta+o(1))H$. This proves (8).

More generally each sign and each divisor $d\mid a$ defines a disjoint list of exactly doubled primes $p\ge5$ of residue order $d$ for $\sigma_h\eta$. Apart from the primes of $6a$, a prime of $C^X_{h,d}$ belongs to precisely that order. At most $\lfloor 2\delta/P\rfloor$ of the $2L_X$ lists can have log product of full doubled upper powers at most $x^{s+o(1)}$, with a common error tending to zero. Indeed one can repeat the preceding proof for just those lists, leaving in the retained part any primes of other orders dividing $6a$. These add $o(H)$ in prime logs and do not affect high counts by §2. This last assertion includes the orders $d=1$.
