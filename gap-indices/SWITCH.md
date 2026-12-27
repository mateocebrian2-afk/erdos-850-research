# A growing prime exponent when 2 rises at the square endpoint

## 1. Scope and bound

Use the [hypotheses of PR #117](../gap-nine/README.md). Thus $M>N\ge3$ are integers, and $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors at $h=-1,0,1$. For consecutive shifts $i<j$ and the remaining endpoint $k$, put
$$
g_h=\gcd(X_h,Y_h),\qquad F_h=Y_h/\gcd(Y_h,X_h^2),\qquad
Z=F_iF_j,\qquad n=X_k,\quad m=Y_k,\quad g=g_k .
$$
Assume $Z\le M^{1/100}$, $m/n$ is a rational square, and exactly eight primes change exponent among nine primes in total. Assume 3 is the unchanged prime, 5 is absent, 2 is the selected rise at $k$, $\nu_2(n)=1$, and $3\nmid g$.

By [PR #117, SWITCH §2](../gap-nine/SWITCH.md), we can write
$$
n=2q^l,\quad m=2^{2A+1}q^v,\quad q-k=2^s3^e,
\quad l>198v,\quad s\ge2,\quad e\ge1,\quad 3^{e-1}\mid A
$$
with $q>5$ and $l$ primes and $v,A$ positive integers. Since $l-v$ is even, $v$ is odd.

**Proposition.** Put $x=\log M$, using natural logarithms except for $\log_3$. Then
$$
\boxed{x<15l^2(1+e),\qquad
 l>\sqrt{\frac{x}{15(2+\log_3 x)}},\qquad
 \log q<\sqrt{15x(2+\log_3 x)}.}
$$
In particular no fixed exponent $l$ can persist at arbitrarily large heights in this branch. The proof gives an explicit bound under the stated assumptions. The reduction of general nine-prime configurations to the small-prime restrictions in PR #117 is asymptotic. The case $3\mid g$ is outside this proposition.

## 2. A large common modulus at the other endpoint

Write $h=-k$ and $Q=kq$. Since $l$ and $v$ are odd,
$$
 X_h=2k(Q^l-1),\qquad Y_h=2k(4^A Q^v-1),\qquad Q-1=k2^s3^e.
$$
The valuation of $Y_h$ at 2 is one. Since $Q\equiv1\bmod3$ and $l>3$ is prime, $\Phi_l(Q)=1+Q+\cdots+Q^{l-1}$ is prime to 3. Thus $\nu_3(X_h)=e$, and the exponent of 3 in $Y_h$ is the same. Put $G=g_h/(2\cdot3^e)$, an integer coprime to 6. Then
$$
G\mid\Phi_l(Q),\qquad 4^A Q^v\equiv1\bmod G. \tag{1}
$$
We will use $M>2^{800}$, $n\ge M/(4Z)$ and $g_h\ge\sqrt{M/(2Z)}$ from [PR #115, §2](../gap-escape/README.md).

Suppose for contradiction that $x\ge15l^2(1+e)$. In particular $l\ge199$, $x>552$, and $(1+e)\log3\le 1.1x/(15l^2)$. Consequently
$$
\log G\ge 0.495x-\tfrac32\log2-e\log3>0.49x. \tag{2}
$$
For the last inequality use $\tfrac32\log2<\log3$. Since $M/(4Z)\le n\le M$, we have
$$
0.98x<0.99x-\log8\le l\log q<x.
$$
The bounds $q-k\ge q/2$ and $2^s=(q-k)/3^e<q$ give
$$
0.97x/l<s\log2<x/l,
$$
because $\log2+e\log3\le1.1x/(15l^2)<0.01x/l$. Also $M/2\le m<2M$ and $v\log q<x/198$ give
$$
0.96x<x-2\log2-x/198<2A\log2<x .
$$

## 3. Approximating two exponents and taking a resultant

Put $\alpha=2A/s$. The preceding inequalities give $0.96l<\alpha<l/0.97$. Among the four fractional parts of $0,\alpha,2\alpha,3\alpha$ on the unit circle two have circular distance at most $1/4$, since the four gaps sum to one. Hence there are integers $1\le j\le3$ and $b$ with $|b-j\alpha|\le1/4$. In particular
$$
1\le b\le 3l/0.97+1/4<3.1l,\qquad
\delta=bs-2Aj,\qquad |\delta|\log 2\le (s\log2)/4<x/(4l).
$$
Write $\delta_\pm=\max(\pm\delta,0)$ and form the integer polynomial
$$
F(T)=2^{\delta_-}(T-1)^b T^{vj}-k^b 2^{\delta_+}3^{eb}.
$$
By (1), $F(Q)\equiv0\bmod G$. It follows that
$$
G\mid R,\qquad R=\operatorname{Res}(\Phi_l,F)=\prod_{\zeta}F(\zeta),
$$
where $\zeta$ runs over the nontrivial $l$-th roots of unity. Indeed multiplication by $F$ modulo the monic polynomial $\Phi_l$ has an integer matrix with determinant $R$, as is seen by evaluating at the distinct complex roots. Its adjugate applied to the constant polynomial 1 gives an integer polynomial $B$ with $FB\equiv R\bmod\Phi_l$. Evaluation at $Q$ proves divisibility even for composite $G$.

If $F(\zeta)=0$ for one root, the same holds for all of them since $l$ is prime and $\Phi_l$ is irreducible by Eisenstein after translation by 1. Taking absolute values of the products on the two sides of the putative equality gives
$$
2^{(l-1)\delta_-}l^b=2^{(l-1)\delta_+}3^{eb(l-1)}
$$
because $\Phi_l(1)=l$. This is impossible since $l>3$ and $b>0$. Thus $R\ne0$.

Finally $|\zeta-1|\le2$ gives $|F(\zeta)|\le 2^{1+|\delta|+b}3^{eb}$. Therefore
$$
\begin{aligned}
\log G&\le\log|R|\\
&\le (l-1)\bigl(\log2+|\delta|\log2+b(\log2+e\log3)\bigr)\\
&<x/4+3.5l^2(1+e)\\
&\le(1/4+3.5/15)x<0.49x.
\end{aligned}
$$
Here $3.1\cdot1.1+0.7/199<3.5$. This contradicts (2). The remaining two bounds follow from $3^{e-1}\le A<x$ and $l\log q<x$.
