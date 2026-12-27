# The two small divisors of the index

27 December 2026 · Independent part of [the Pell index argument](README.md)

Let $i<j$ be consecutive positions and let $k=\pm1$ be the remaining shift. Here $m=M+k$, $x=\log M$, $y=\log x$, $H=y^2/\log y$ and $\theta=\varepsilon^r$ is the upper Pell unit defined in the main note. We prove the following proposed estimate using the results of H. Pastén, [*Shimura curves and the abc conjecture*](https://arxiv.org/pdf/1705.09251), J. Number Theory 254 (2024). All internal numbers refer to the linked arXiv text.

$$
\boxed{\gcd(r,6)>1\quad\Longrightarrow\quad
\log\operatorname{rad}(m)\ge(3/16-o(1))H.} \tag{1}
$$

This part only uses the upper triple. Matching gives $\operatorname{rad}(m)\mid g_k$ and $Z>T^2g_k^2/4$, yielding $3/8$ for $\log Z-2\log T$. No estimate from the $5/3$ preprints is needed. A shorter proof gives $3/22$ in (1), hence $3/11$ in the matching application.

## 1. Two elliptic curves

Take $q=2$ or $3$ dividing $r$ and put $t=\operatorname{Tr}(\varepsilon^{r/q})$. We have $\log t=x/q+O(1)$ and $4m=P_q(t)+6k$.

* For $q=2$ let $c=(1-3k)/2\in\{2,-1\}$. Then $4m=t^2-4c$. The curve
$$
E:\quad v^2=z^3+t z^2+c z
$$
has $c_4=16(t^2-3c)$ and discriminant $16c^2(t^2-4c)=64c^2m$.

* For $q=3$ write $w=-kt$ and $F=w^3-3w-6=-4km$. Put
$$
A=w^2+6w+1,\qquad J=3w^3+3w^2+9w+17 .
$$
Direct expansion gives $J^2-A^3=8F^2$ and $\operatorname{Res}_w(F,A)=1024$. The curve
$$
E:\quad v^2=z^3-3Az+2J
$$
has $c_4=144A$ and discriminant $-2^9 3^3 F^2=-2^{13}3^3m^2$.

Thus for $p\ge5$ of $m$ the displayed model has unit $c_4$ at $p$ and discriminant divisible by $p$. It is minimal with multiplicative reduction, with geometric component number
$$
c_p(E)=\nu_p(\Delta_{\min})=\lambda\,\nu_p(m),\qquad
\lambda=1\ (q=2),\quad \lambda=2\ (q=3).
$$
Every other prime outside $S=\{2,3\}$ has good reduction. The conductor $L$ satisfies $\log L=\log\operatorname{rad}(m)+O(1)$, using the bounded conductor exponents at 2 and 3.

## 2. A first bound by direct application of Theorem 16.1

It suffices to work on subsequences with $\log\operatorname{rad}(m)=O(H)$, passing to fixed $q,k$. By [the fixed-field argument](THRESHOLD.md#2-a-root-and-a-ratio), at every $0<u<1$ the number of primes with $\nu_p(m)>\exp(uy)$ is at least $(1-u-o(1))y/\log y$. Thus $L\to\infty$ and the number of primes of $m$ tends to infinity. Integrating using Fatou's lemma gives
$$
\liminf\frac1H\sum_{p\mid m,\ p\ge5}\log\nu_p(m)\ge1/2.
$$
Indeed an exponent $e$ contributes $\min(y,\log e)/H$ to the integral after scaling.

Factor $L=D_0 M_0$ by putting into $M_0$ the full parts at 2 and 3 and the two or three smallest primes of $m$ above 3 so that $D_0$ has evenly many prime factors. Thus $D_0$ is squarefree and coprime to $M_0$. This is an admissible factorization and $\log M_0=o(\log L)$ since the number of prime factors tends to infinity. The omitted terms cost $O(y)=o(H)$. By [Pastén, Theorem 16.1](https://arxiv.org/pdf/1705.09251#page=65),
$$
\sum_{p\mid D_0}\log c_p(E)\le(11/3+o(1))\log L .
$$
This gives $\liminf\log\operatorname{rad}(m)/H\ge 3/22$ directly.

## 3. Normalize before estimating the correction

Put $d_0=\gcd_{p\ge5,\ p\mid m}\nu_p(m)$. The normalized fixed-field argument in [§2 of the appendix](THRESHOLD.md#2-a-root-and-a-ratio) and the very same integration give
$$
\liminf\frac1H\sum_{p\mid D_0}\log\frac{\nu_p(m)}{d_0}\ge1/2. \tag{2}
$$
This is where it matters that the common divisor is removed inside the counting argument.

We explain the modification to Pastén's proof. In [§6.9, equation (14)](https://arxiv.org/pdf/1705.09251#page=33), switch the factors of $D_0$ in pairs. For $L=dprm'$ at one such step, with $p,r$ denoting the primes being moved, the degree ratio is
$$
\frac{\delta_{d,prm'}}{\delta_{dpr,m'}}
=\frac{u_{d,p,r,m'}\,c_p(E)c_r(E)}
{i_p(d,prm')^2 j_r(dpr,m')^2}.
$$
Here $u_{d,p,r,m'}$ is positive with bounded multiplicative height. The image term $i_p$ is bounded in terms of $S$ by Lemma 6.14.

The level $m'$ always retains at least two multiplicative primes. By [Lemmas 6.15 and 6.16](https://arxiv.org/pdf/1705.09251#page=31), for every prime $a\ge5$ dividing $m$, and every prime $\ell$,
$$
\nu_\ell(j_r(dpr,m'))\le\nu_\ell(c_a(E))+\alpha_S(\ell).
$$
Use 6.15 for $a\mid dpr$, including $a=r$, and 6.16 for $a\mid m'$. Take the maximum of the two fixed error functions, supported on primes up to 163. Taking the **minimum over $a$** for each $\ell$ shows $j_r(dpr,m')\mid C_S\lambda d_0$ with $C_S$ fixed. The square of this term accounts for exactly two powers of the normalizing divisor, one for each prime moved. Thus telescoping gives
$$
\sum_{p\mid D_0}\log\frac{\nu_p(m)}{d_0}
\le\log\delta_{1,L}-\log\delta_{D_0,M_0}+O_S(\omega(D_0)). \tag{3}
$$
There is no assumption of surjectivity of the maps on component groups.

For precision about the remaining input, use [Pastén §16.1, equations (51)–(53)](https://arxiv.org/pdf/1705.09251#page=65) to estimate the **degree ratio alone**. With the normalizations there, its logarithm is
$$
2\log|c_f|+2\log\|f\|_2-2\log\|f_{D_0,M_0}\|_2+O(\log\log L).
$$
Here the Faltings height difference is bounded as in that proof. Corollary 10.2 gives $|c_f|\ll_S1$. The classical squared norm is $O(L\log L)$. The integral differential on the other curve satisfies the bound from Theorem 14.1 used just before (55),
$$
-2\log\|f_{D_0,M_0}\|_2\le (5/3+o(1))\log L+\log M_0 .
$$
This $5/3$ is the exponent in the published norm estimate. Combining it with the classical norm costs $8/3$ in total. The extra $\log D_0$ in the general product estimate comes from the correction already handled in (3). Since $\omega(D_0)=o(\log L)$, (2)–(3) yield
$$
1/2\le (8/3)\liminf\log\operatorname{rad}(m)/H .
$$
This proves (1). The switch with the normalized gcd and the use of the degree ratio are the steps particularly deserving independent review.
