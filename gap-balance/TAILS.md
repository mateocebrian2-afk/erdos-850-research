# Large multiplicities at or above exact doubling

27 December 2026 · Proposed partial results on Erdős #850

## 1. Setting and conclusions

Let $M>N\ge3$, $X_h=N+h$, $Y_h=M+h$, with the same prime divisors at $X_h,Y_h$ for each $h=-1,0,1$. Use consecutive shifts $i<j$ and let $k$ be the remaining shift. Write
$$
\begin{gathered}
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y,\qquad
F_h=Y_h/\gcd(Y_h,X_h^2),\qquad Z=F_iF_j,\\
B_h=\prod_{\substack{p\mid Y_h\\\nu_p(Y_h)=2\nu_p(X_h)}} p,\qquad
J_h=\prod_{p\mid B_h F_h}p^{\nu_p(Y_h)},\qquad
J'_h=\prod_{p\mid B_h}p^{\nu_p(Y_h)}.
\end{gathered}
$$
Thus $J_h$ retains the full upper prime powers where the upper exponent is **at least** twice the lower exponent. The factor $J'_h$ retains only exact doubling. Empty products are one.

Consider the hypothetical limiting regime of [PR 104, §§2–5](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md) with
$$
\frac{\log Z}{H}\to\ell=\frac{b(1+b)}{3(1+2b)},\qquad
s=\frac{1+b}{1+2b},\quad A=1-s,\quad P=A^2/2,\quad C=\ell-2P .
$$
We use that note's analytic inputs and [PR 106, §§2 and 6](https://github.com/mateocebrian2-afk/erdos-850-research/blob/be18504b4c7d152728daa6a4ab72283313d0a702/gap-primitive/README.md). The choice $b=3/8$ uses Pastén's earlier valuation product estimate. The choice $b=3/5$ additionally requires the proposed $5/3$ step in the [CM appendix of PR 104](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md). All conclusions refer to one configuration at a time and allow all Pell indices to equal one.

For $b=3/5$ put
$$
a_0=1-\sqrt{41/605},\qquad
\lambda_0=a_0-8/11=3/11-\sqrt{41/605}=0.01240325\ldots .
$$

**A. Growth without a bound on the doubled radical.** At $\ell=8/55$,
$$
\boxed{\log(J_iJ_j)\ge x^{a_0-o(1)}.} \tag{1}
$$
At least one prime in $B_iF_iB_jF_j$ must exceed $x^{\lambda_0/2-o(1)}$. If $\log(B_iB_j)=O(H)$ we get a stronger count. For any fixed $0\le\lambda<\lambda_0$, at least
$$
(\lambda_0-\lambda-o(1))\,\frac y{\log y} \tag{2}
$$
distinct primes in this product satisfy both $p>x^\lambda$ and $\nu_p(Y_h)>x^{s+\lambda}$ at their position. We can retain only the primes with $\nu_p(Y_h)-2\nu_p(X_h)\in\{0,1\}$ here.

**B. Exact doubling versus excess one.** Suppose instead that $\log(J'_i J'_j)\le x^{s+o(1)}$ at $\ell=8/55$. Then (2) holds with **excess exactly one** and without any assumption on $\log(B_i B_j)$. The product of such primes for $\lambda=0$ has log size at least $(2/605-o(1))H$. Section 4 gives a continuous version between these cases.

**C. The opposite position.** For either choice of $b$, write $L_*$ for the individual lower bound on $\liminf\log B_i/H$ in PR 106. If $\log J'_j\le x^{s+o(1)}$, the lower bound on $\liminf\log B_i/H$ rises to $L_*+P/2$. This works in both orientations.

| $b$ | $\ell$ | $s$ | $P$ | $C$ | $L_*$ | $L_*+P/2$ |
|---|---:|---:|---:|---:|---:|---:|
| $3/8$ | $11/112$ | $11/14$ | $9/392$ | $41/784$ | $331/1568$ | $349/1568$ |
| $3/5$ | $8/55$ | $8/11$ | $9/242$ | $43/605$ | $149/484$ | $79/242$ |

At $\log B_i/H\to L_*$ we must have $\log J'_j=x^{1-o(1)}$. In particular $B_j$ has a prime at least $x^{A/2-o(1)}$. If $\log B_j=O(H)$, at least $((A-\lambda)/2-o(1)) y/\log y$ distinct primes of $B_j$ exceed $x^\lambda$ and have $\nu_p(Y_j)>x^{s+\lambda}$ for each fixed $0\le\lambda<A$.

These statements are necessary conditions. The first row in the table considers the older estimate on its own. It gives no positive $\lambda_0$ in A or B.

## 2. Equality in the earlier estimates

Put
$$
\begin{gathered}
g_h=\gcd(X_h,Y_h),\qquad c_h=g_h/\gcd(g_h,Y_h/g_h),\qquad
n=X_k,\quad m=Y_k,\\
\Delta=M-N,\qquad W=Z\Delta^2/(Y_iY_j),\qquad
U=ZX_i^2/Y_i,\qquad V=ZX_j^2/Y_j .
\end{gathered}
$$
The integer $W$ lies strictly between $0$ and $Z$, since $\gcd(X_h^2,Y_h)=\gcd(\Delta^2,Y_h)$ and $Y_i,Y_j$ are coprime. The earlier identities yield
$$
\frac{\log g_k}{H}\to P,\qquad
\frac{\log(c_i c_j)}{H}\to C,\qquad
\frac{\log\operatorname{sf}(Z c_i c_j)}{H}\to\delta=\ell+C.
$$
Here $\operatorname{sf}$ is the squarefree part. In particular, the total log of primes of exponent at least two in $Zc_ic_j$ is $o(H)$.

Write $f_w(u)=(\log y/y)\#\{p:\nu_p(w)>x^u\}$ for $0<u<1$. A superscript restricting the count to a set of primes will be explained when used. Define
$$
s_M(w)=\max\big(\{0\}\cup\{\log(\nu_p(w)/p)/y:p\mid w\}\big).
$$
We claim
$$
\begin{aligned}
f_n(u),f_m(u),f_U(u),f_V(u)&\longrightarrow (1-u)/2\qquad(s<u<1),\\
s_M(w)&\le s+o(1)\qquad(w=n,m,U,V,Y_i,Y_j).
\end{aligned} \tag{3}
$$

Indeed $s_M(n),s_M(m)\to s$ by PR 104. For $S=f_U+f_V$ we have $\liminf S\ge G=\max(1-u,2s-2u)$ pointwise. Also $\int_0^1 S\to\int_0^1G$ by the product estimate of PR 104 applied along any subsequence realizing the upper limit, since $3\ell-2P=b\int_0^1G$. Thus $S\to G$ in $L^1$ by dominated convergence of $(G-S)_+$. For $s<v<1$ we likewise have
$$
\int_v^1(f_n+f_m)\,du\ \longrightarrow\ \int_v^1(1-u)\,du .
$$
In fact the integral above any $s+\eta<v$ costs at most $\log g_k/H$ eventually. The high primes divide $g_k$, cannot be high in both entries and contribute at most $\log p/H$ each by $s_M(n),s_M(m)\to s$. Subtract the Fatou lower bound from $s+\eta$ to $v$ and let $\eta\downarrow0$, using $\int_s^1(1-u)\,du=P$. The reverse inequality follows directly from Fatou. Both sums therefore converge pointwise on $(s,1)$ by monotonicity and continuity of the limits. Every mixed pair of counts has lower limit at least $1-u$ by PR 104. Taking subsequential limits at fixed $u$ now forces all four individual limits in (3).

If either $s_M(U)$ or $s_M(V)$ exceeded $s$ by a fixed amount along a subsequence, the other entry would receive a strictly larger local lower bound than $s-u$ on $0<u<2s-1$ by the local transfer in PR 104. The first entry already receives $s-u$ from $m$. This contradicts the integral for $S$.

For $Y_i$ or $Y_j$, a violation would give some $p$ with $E=\nu_p(Y_h)\ge p x^{s+\eta}$ for fixed $\eta>0$. Hence $\log p=O(y)$ and $\nu_p(\Delta)\ge E/2-O(H)$ by the identity for $W$. We have
$$
U-W=V-Z=(Z+W)Y_i-2Z\Delta,\qquad
U+Z=V+W=(Z+W)Y_j-2Z\Delta .
$$
Thus both $U,V$ approximate nonzero rational targets of height $O(H)$ at $p$ to valuation at least $E/2-O(H)$, also in relative terms. Neither equals its target for large $M$, by size. The [local threshold estimate](../gap-height/README.md) applies to $U,V$, whose log radicals are $O(H)$. It gives the same contradiction on $0<u<2s-1$. This argument for (3) uses no upper bound for the radicals of $Y_i,Y_j$.

## 3. Grouping the exceptional upper prime powers

Pass to further subsequences so the following limits exist for $h=i,j$.
$$
\begin{gathered}
C_h=\lim \log c_h/H,\quad D_h=\lim\log(F_h c_h)/H,\quad
L_h=\lim \log B_h/H\in[0,\infty],\\
\xi_h=\lim\frac{\log\max(1,\log J_h)}{y},\qquad
\xi'_h=\lim\frac{\log\max(1,\log J'_h)}{y}.
\end{gathered}
$$
In particular $\xi_h,\xi'_h\in[0,1]$ and $D_i+D_j=\delta$. We show
$$
\boxed{C_h\ge P/2+\frac{(1-\max(s,\xi_h))^2}{4},\qquad
D_h\ge P/2+\frac{(1-\max(s,\xi'_h))^2}{4}.} \tag{4}
$$

For the first inequality discard $J_h$ from the factorization of $Y_h$. The remaining primes divide $c_h$ by matching and the valuation formula $\nu_p(c_h)=(2\min(v,w)-w)_+$ for $v=\nu_p(X_h)$ and $w=\nu_p(Y_h)$. For the second discard $J'_h$ instead. The remaining primes divide $F_h c_h$. Denote either discarded product by $J$ and the corresponding limit by $\xi$. For $u>\max(s,\xi)$ we have
$$
\liminf f_{Y_h/J}(u)\ge (1-u)/2 . \tag{5}
$$
To prove this use $Y_h/m=1+(h-k)/m$ at the real place. Keep the union of the primes counted for $Y_h/J$ and $m$ as individual generators, and include the **whole** of $J$ in the one remaining generator with the low powers of $Y_h/J$ and $m$. Its logarithmic height is at most $O(Hx^u)$, because $\log J\le x^u$ eventually and $\log\operatorname{rad}(m(Y_h/J))=O(H)$. The individual prime heights sum to $O(H)$. As in the [real threshold argument](../gap-height/README.md), for $l$ primes in the union, [Pastén, Theorem 2.1(i)](https://arxiv.org/pdf/2312.03566#page=3) and arithmetic-geometric mean give
$$
(1-u-o(1))y\ \le\ O(\log y)+l\log(KH/l)
$$
with fixed $K$ and zero last term when $l=0$. Hence $\liminf l\log y/y\ge1-u$. Subtract $f_m$ using (3). This proves (5) without a size restriction on $B_h$.

To account for $P/2$ in (4), let $W_i=U,W_j=V$. High primes of $W_h$ divide $c_h$ by $W_h=F_{h'}c_h(X_h/g_h)^2$ for the opposite member $h'$, with $\operatorname{rad}(X_h/g_h)\mid c_h$. They are disjoint from the high primes in $Y_h$ for any fixed positive thresholds. Indeed a high prime of $W_h$ must divide $X_h/g_h$ since $\log(F_{h'}c_h)=O(H)$, so $\nu_p(c_h)=\nu_p(Y_h)$ at this prime and the latter is $O(H)$.

For any of these counts, a prime of exponent $e$ contributes at most $\log p/H$ to its integral above $s+\eta$ for each fixed $\eta>0$. This follows from $(\log e-(s+\eta)y)_+/H\le\log p/H$ by (3). Integrate $f_{W_h}$ above $s+\eta$ and the count in (5) above $\max(s,\xi)+\eta$, omitting empty intervals. The two sets of contributions fit inside the respective log product in (4). Apply Fatou and then let $\eta\downarrow0$. This proves (4).

Summing the first inequalities of (4) gives
$$
\sum_{h=i,j}\frac{(1-\max(s,\xi_h))^2}{4}\le C-P .
$$
For $b=3/5$ one has $2(C-P)=41/605$, so $\max(\xi_i,\xi_j)\ge a_0$. This proves (1) by subsequences. For primes bounded by $L\ge2$ in either product, (3) bounds the sum of their upper exponents times $\log p$ by
$$
x^{s+o(1)}\sum_{p\le L}p\log p\ \le\ x^{s+o(1)}L^2\log L .
$$
This proves the prime-size conclusion of A by taking $L=x^{\lambda_0/2-\eta}$ for fixed small $\eta>0$.

## 4. Counting the excess-one primes

For the unconditional tradeoff put $q=\max(s,\xi'_i,\xi'_j)$. Let $\mathcal E$ be the set of primes with $\nu_p(Y_h)-2\nu_p(X_h)=1$ at $h=i$ or $j$. For any $s\le v_0<1$ let $K(v_0)$ count primes in $\mathcal E$ of upper exponent greater than $x^{v_0}$, normalized by $\log y/y$, and let $L(v_0)$ be their summed logs divided by $H$. Write $v_*=\max(q,v_0)$. Then
$$
\begin{aligned}
\liminf K(v_0)&\ge \big(1-v_*-\sqrt{2(C-P)}\big)_+,\\
\liminf L(v_0)&\ge \big((1-v_*)^2/2-(C-P)\big)_+ .
\end{aligned} \tag{6}
$$
When $\log(B_iB_j)=O(H)$ the same result holds with $q=s$ and $\mathcal E$ enlarged to include exact doubling. Indeed in this version use $J=1$ in the proof of (5), since the entire log radicals of $Y_i,Y_j$ are $O(H)$.

Here are the details. For $u>v_*$ the sum of the two remaining counts in (5) has lower limit at least $1-u$. Among the primes counted, those outside $\mathcal E$ belong to $c_i c_j$ or occur at exponent at least two in $Z$. The latter primes have total log $o(H)$ by §2. Their integrals above $s+\eta$ are therefore $o(1)$. By disjointness with the corresponding high $W_h$ and coprimality across positions, the integrals for the $c_i c_j$ primes above $v_*+\eta$ have upper limit at most
$$
C-\frac{(1-s-\eta)_+^2}{2}.
$$
Indeed the high $W_i,W_j$ integrals above $s+\eta$ already require the subtracted term. For fixed small $\eta>0$ and $v_*<1$, the integral of the part in $\mathcal E$ above $v_*+\eta$ is at most $L(v_0)$ eventually, again by (3). Using (5) and Fatou then sending $\eta\downarrow0$ proves the log bound in (6). For the count bound pass to a subsequence realizing the lower limit $K_*$ of $K(v_0)$, assumed finite. At each $u>v_*$ the counts outside $\mathcal E$ have lower limit at least $(1-u-K_*)_+$. Integrate as above to obtain $(1-v_*-K_*)_+^2/2\le C-P$, as claimed. For $v_*=1$ both bounds are trivial.

In A with bounded log radical, and in B with $\log(J'_iJ'_j)\le x^{s+o(1)}$, we may take $q=s$ for the indicated sets. The count in (2) follows by using $v_0=s+\lambda+\eta$, since (3) forces $p>x^\lambda$ at that threshold. Let $\eta\downarrow0$. For B the log bound at $v_0=s$ is $2P-C=2/605$.

## 5. The tradeoff for exactly doubled primes in the opposite position

From PR 106 we have $\liminf\log\operatorname{rad}(Y_i)/H\ge R_* =3b(1+(2s-1)^2)/4-P$, without any restriction on the opposite radical. Since $\operatorname{rad}(Y_i)=B_i\operatorname{rad}(F_i c_i)$, (4) gives
$$
\boxed{L_i\ge R_*-\delta+D_j
\ge L_*+\frac{(1-\max(s,\xi'_j))^2}{4},\qquad
L_*=R_*-\delta+P/2.} \tag{7}
$$
Interchanging $i,j$ is allowed. At $\xi'_j\le s$ this gains $P/2$. If $L_i=L_*$, we must have $\xi'_j=1$ and $D_j=P/2$. The same prime-size argument as in §3 gives the asserted $x^{A/2-o(1)}$ for a prime of $B_j$.

Assume additionally $\log B_j=O(H)$. Now $\liminf f_{Y_j}(u)\ge(1-u)/2$ on $s<u<1$ by the real argument with $J=1$. The sum of logs of the high primes of $Y_j$ in $F_j c_j$, above any fixed threshold $x^v$ with $v>s$, is $o(H)$. Indeed $D_j=P/2$, and the disjoint high primes of $V$ above $x^{s+\eta}$ already consume at least $(1-s-\eta)^2/4$ of this normalized sum for every small $\eta>0$. Let $\eta\downarrow0$. Each prime of $Y_j$ above $x^v$ has $\log p\ge (v-s-o(1))y$ by (3), so the normalized count of these exceptional primes tends to zero. All the remaining high primes belong to $B_j$. Taking $v=s+\lambda+\eta$ and sending $\eta\downarrow0$ proves the last assertion of C.

The arguments do not rule out the proposed limiting regime. In particular, large exact-doubling products and large excess-one products are both allowed.
