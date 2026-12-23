# The excess identity, its Pell form, and why the fourth-power route meets an abc-type barrier

Mateo Cebrian Fraile · 22 December 2026 · Partial result and barrier analysis

This note follows the "next step" of the eighteenth result. We tried to couple the fourth-power corollary ([FOURTH_POWER_FREE_THEOREM.md](FOURTH_POWER_FREE_THEOREM.md)) with the Pell structure of the larger start. It contains two proved statements, then an explanation of why they do not close the problem. The obstruction left over is of abc / Wieferich type.

Notation: $R(n)=\operatorname{rad}(n(n+1)(n+2))$, $N=n(n+1)(n+2)$, and $e_p=v_p(N)$.

## 1. Exact excess identity

**Proposition 1.** For every $n\ge1$,

$$R(n)^3\,E(n)=N\,A(n),\qquad E(n)=\prod_{e_p\ge4}p^{\,e_p-3},\qquad A(n)=\prod_{e_p=1}p^2\prod_{e_p=2}p .$$

*Proof.* $R(n)=\prod_{p\mid N}p$, so $R^3/N=\prod_p p^{3-e_p}$. Collect the factors by the value of $e_p$; primes with $e_p=3$ contribute 1. $\square$

**Corollary 1.** If $x<y$ is an Erdős #850 pair, then

$$E(y)>A(y)\Big(1+\frac1y\Big)\Big(1+\frac2y\Big).$$

In words: the excess $\prod p^{e-3}$ over primes appearing to exponent at least 4 in $y(y+1)(y+2)$ exceeds the square of the product of the primes of exponent 1, times the primes of exponent 2.

*Proof.* $R(y)\mid y-x$ gives $R(y)<y$; substitute into Proposition 1. $\square$

This sharpens the fourth-power corollary, which is the special case $E(y)>1$. It is an equivalent form of $R(y)<y$, so it adds no new arithmetic information. Its use is to display which primes have to do the work.

## 2. Pell form of the excess

Let $d=\operatorname{sf}(y(y+2))$. Write $T_k+U_k\sqrt d$ for the $k$-th power of the fundamental unit $T_1+U_1\sqrt d$, so that $y+1=T_k$. The index $k$ is determined by the central radical (fourteenth result). The Chebyshev factorisations below are classical:

* $k$ odd: $T_k-1=(T_1-1)H^2$ and $T_k+1=(T_1+1)G^2$, with integers $H,G$ obtained from the third- and fourth-kind Chebyshev polynomials at $T_1$. For example $T_3\mp1=(T_1\mp1)(2T_1\pm1)^2$.
* $k=2m$ even: $T_k-1=2dU_m^2$ and $T_k+1=2T_m^2$.

**Proposition 2.** Write $\xi(m)=m/\operatorname{rad}(m)$. In any #850 pair:

* if $k$ is odd, $\ \xi(H)\,\xi(G)\,\xi(T_k)>\dfrac{y}{2U_1\sqrt d}>\dfrac{y}{2T_1}$;
* if $k=2m$, $\ \xi(U_m)\,\xi(T_m)\,\xi(T_k)>\dfrac{y}{2\sqrt d}$.

*Proof (odd $k$).* $H\mid y$, $T_k=y+1$ and $G\mid y+2$. Their pairwise gcds divide 2, so $R(y)\ge\operatorname{rad}(HGT_k)\ge\operatorname{rad}H\operatorname{rad}G\operatorname{rad}T_k/2$. Combining with $R(y)<y$ gives $\xi(H)\xi(G)\xi(T_k)>HGT_k/(2y)$. Now $H^2G^2=y(y+2)/(T_1^2-1)=y(y+2)/(dU_1^2)$, so $HG=\sqrt{y(y+2)}/(U_1\sqrt d)>y/(U_1\sqrt d)$, and $T_k>y$. Finally $U_1\sqrt d<T_1$.

*Proof (even $k$).* $U_m$, $T_m$ and $T_k$ are pairwise coprime, since $T_m^2-dU_m^2=1$ and $T_k$ is coprime to $T_k\pm1$. So $R(y)\ge\operatorname{rad}U_m\operatorname{rad}T_m\operatorname{rad}T_k$. Then $U_mT_m=U_k/2$ and $U_k\sqrt d=\sqrt{y(y+2)}$. $\square$

**Size of the right-hand side.**

* For odd $k\ge3$, $y\ge T_3-1>4T_1^3-4T_1$, so the bound exceeds roughly $2T_1^2\gtrsim y^{2/3}$.
* For even $k=2m$, $y=2dU_m^2$ exactly, so $\sqrt d=\sqrt{y/2}/U_m$ and the bound equals $U_m\sqrt{y/2}\ge\sqrt{y/2}$.
* For $k=1$ the statement is empty: then $H=G=1$, and $y+1$ is itself the fundamental solution.

**Check.** `pell_excess_check.py` verifies both factorisations and the implication for random $d\le3000$, $k\le5$ and $y<2^{40}$. Among those cases, only $y=5830$ ($d=2915$, $k=2$) satisfies the excess inequality, and it has $R(y)=2{,}081{,}310>y$. So the inequality is necessary but far from sufficient.

## 3. Why this does not close the problem

The free square structure $(T_1\mp1)\cdot\square$ has been divided out, and Proposition 2 asks for a large power excess in the *remaining* terms. Those terms are Lucas and Lehmer sequence terms. Their prime valuations follow the rank-of-apparition law $v_q(X_n)=v_q(X_\rho)+v_q(n/\rho)$ (Lucas, Lehmer; Sanna 2016 for a modern account). Hence the excess splits into two parts:

* a part from primes dividing $k$, which is at most $k^2$ in total because the endpoint exponents are doubled;
* a *Wieferich-type* part from primes $q$ with $q^2$ already dividing the term at its rank $\rho_q$.

Since $k\asymp\log y/\log T_1$, Proposition 2 forces the Wieferich-type part to exceed about $y^{2/3}/\log^2y$ for odd $k\ge3$, or $\sqrt y/\log^2y$ for even $k$. Primes with $q^2$ dividing their primitive term are expected to be very rare (heuristic density about $\sum1/q$ over the relevant primes). However, no unconditional bound on them is known. Bounding them is equivalent in strength to the abc-type results that make #850 hard: Shorey and Tijdeman (arXiv:1612.05438, Theorem 9.1) obtain the full result from an explicit abc conjecture.

**Conditional statement (not proved unconditionally).** Suppose that for $d=d_y$ the primitive parts of $T_n$, $H_n$, $G_n$ are squarefree away from primes dividing $n$. Then Proposition 2 fails for all large $k\ge2$. Only $k=1$ remains, where $y+1$ is the fundamental solution $T_1$ of $X^2-dY^2=1$ with $d=\operatorname{sf}(y(y+2))$.

**Conclusion.** Within this approach, the fourth-power route ends at Proposition 2. It turns $R(y)<y$ into a precise demand for exceptional (Wieferich-type) square factors in Pell sequences, and it isolates the case $k=1$. Turning it into an unconditional exclusion would require unconditional control of those square factors, which we do not have. For now we recommend returning to methods that use *both* starts of the pair: the interval pipeline, the $D$ cutoff, and the two-sided sieves.

No novelty is claimed for Proposition 1 or the factorisations. The application to #850 has not been externally reviewed.
