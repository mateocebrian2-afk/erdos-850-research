# The omitted position and the product over all three shifts

27 December 2026 · Companion to [the main note](README.md) on Erdős #850

## 1. Statement

Consider hypothetical matching triples with integer centers $M>N\ge3$. At each shift $h=-1,0,1$ the entries $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors. Define
$$
g_h=\gcd(X_h,Y_h),\qquad F_h=Y_h/\gcd(Y_h,X_h^2),\qquad
c_h=g_h/\gcd(g_h,Y_h/g_h).
$$
Take consecutive shifts $i<j$, with $k$ the remaining endpoint. Put
$$
n=X_k,\quad m=Y_k,\quad g=g_k,\quad Z=F_iF_j,\quad x=\log M,\quad y=\log x,\quad H=y^2/\log y.
$$
Write $B_k$ for the product of primes dividing $m$ at which the upper valuation equals twice the lower one.

We retain the analytic inputs in [PR 104, §§2–4](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md) and [PR 106, §2](https://github.com/mateocebrian2-afk/erdos-850-research/blob/be18504b4c7d152728daa6a4ab72283313d0a702/gap-primitive/README.md). Take $b=3/8$ using Pastén's product bound, or $b=3/5$ using the [proposed $5/3$ step](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md). Define
$$
\ell_0=\frac{b(1+b)}{3(1+2b)},\qquad
A_0=\frac b{1+2b},\qquad s_0=1-A_0,\qquad P_0=A_0^2/2. \tag{1}
$$

**At the limiting coefficient.** If $\log Z/H\to\ell_0$ along a sequence with $M\to\infty$, then $\log B_k=o(H)$ and the following limits are forced. No index hypothesis is used.

| $b$ | $\ell_0$ | $\log c_k/H$ | $\log\gcd(m,n^2)/H$ | $\log(F_{-1}F_0F_1/M)/H$ |
|---|---:|---:|---:|---:|
| $3/8$ | $11/112$ | $9/784$ | $27/784$ | $25/392$ |
| $3/5$ | $8/55$ | $9/484$ | $27/484$ | $217/2420$ |

In §3 we also give the limiting distribution of the log sizes of the primes at $k$, weighted by those log sizes. In either direction of large multiplicity change almost all this weight occurs at primes having exponent exactly one in the opposite entry. PR 106 also gives large required products of exact doublings at $i,j$.

All these statements are necessary conditions. They do not assert that any of the sequences exist.

## 2. Inputs and the first exact limit

Let $E=\lim \log(F_{-1}F_0F_1/M)/H$ on a subsequence where the limit exists, and put $\ell=\ell_0$. For $w$ in the list $n,m,U=ZX_i^2/Y_i,V=ZX_j^2/Y_j$, define
$$
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>\exp(uy)\},\qquad
s_w=\lim\max\left(0,\max_{p\mid w}\frac{\log(\nu_p(w)/p)}y\right)
$$
for $0<u<1$. We write $z_+=\max(z,0)$. Set $s=\max(s_n,s_m)$ and $I(s)=(1+(2s-1)_+^2)/2$. Pass to subsequences attaining all needed scalar limits, including $P,C,C_k$ for the logs of $g,c_ic_j,c_k$ divided by $H$. These are bounded by the identities $c_hY_h=F_hg_h^2$ and $T^2g^2c_ic_j=4W<4Z$ with $T=2(M-N)/(g_{-1}g_0g_1)$ a positive integer and $W=Z(M-N)^2/(Y_iY_j)$. In particular
$$
E=\ell-2P+C_k,\qquad E\ge C+C_k,\qquad
\gcd(m,n^2)=g^2/c_k. \tag{2}
$$

The inputs cited in §1 give, for distinct slots $w,w'$,
$$
\liminf(f_w(u)+f_{w'}(u))\ge1-u,\qquad
\liminf f_{w'}(u)\ge(s_w-u)_+ .
\tag{3}
$$
For $S=f_U+f_V$ this implies $\liminf S(u)\ge G(u)=\max(1-u,2s-2u)$, with $\int_0^1G=I(s)$. The product estimate and the prime counts at the third position give
$$
3\ell\ge2P+b\limsup\int_0^1 S(u)\,du\ge 2P+bI(s),
\qquad 2P\ge(1-s)^2 . \tag{4}
$$
For the upper limit on the integral, apply the estimate of PR 106, (4) along a further subsequence attaining that upper limit. Thus $s=s_0$, $P=P_0$ and $\int_0^1S\to I(s_0)$ when $\ell=\ell_0$, by strict minimization of $(1-s)^2+bI(s)$.

For any fixed $\eta>0$ with $s+\eta<1$, consider primes of $w=n,m$ above threshold $\exp((s+\eta)y)$. These sets are disjoint for large $M$, since $\log g=O(H)$, and each prime divides $g$ by matching. In the first set $\nu_p(c_k)=\nu_p(g)$, since $\nu_p(n)>\nu_p(m)$. In the second set $\nu_p(c_k)=0$, since $\nu_p(m)>2\nu_p(n)$. Integrating the definitions gives, eventually,
$$
\begin{aligned}
\int_{s+\eta}^1 f_n&\le\frac{\log c_k}{H},&
\int_{s+\eta}^1 f_m&\le\frac{\log(g/c_k)}{H}.
\end{aligned} \tag{5}
$$
Indeed, a prime counted in either integral contributes at most $(\log\nu_p(w)-(s+\eta)y)_+/H\le \log p/H$ by the definition of $s$.

At $\ell=\ell_0$, let $a=s_0+\eta$. On $a<u<1$ each of $f_n,f_m$ has lower limit at least $(1-u)/2$ once $S(u)\to1-u$, by the two mixed pairs in (3). This convergence of $S$ follows from the saturation in (4). In detail, $(G-S)_+\to0$ pointwise and is bounded, so the convergence of integrals gives $\int_0^1|G-S|\to0$. Since $S$ is nonincreasing and $G$ is continuous, this implies convergence at every interior point by bounding $S(u)$ between its averages immediately to the right and left. Applying Fatou to (5) now gives
$$
C_k,\ P_0-C_k\ \ge\ (1-a)^2/4.
$$
Letting $\eta\downarrow0$ yields $C_k=P_0/2$. Equation (2) gives the remaining two tabulated limits. These values hold along the full sequence since they are forced after arbitrary subsequence extraction.

## 3. Distribution of the primes at the third position

Keep $\ell=\ell_0$. For $w=n,m$ let $w'$ be the opposite member of the pair and put
$$
\mathcal P_w=\{p\ge5:\nu_p(w)>x^{s_0},\ \nu_p(w')=1,\ \nu_p(W)=2\}.
$$
For each bounded continuous function $\phi$ on $[0,\infty)$ we claim
$$
\boxed{\lim\frac1H\sum_{p\in\mathcal P_w}\log p\,
\phi\left(\frac{\log p}{y}\right)
=\frac12\int_0^{A_0} t\phi(t)\,dt.} \tag{6}
$$
In particular each set has total log weight $(P_0/2+o(1))H$. They are disjoint, and the sum of $\log p$ over all primes of $g$ outside them is $o(H)$. Thus $\log B_k=o(H)$ since neither set permits exact doubling. Also $\log\operatorname{rad}(g)/H\to P_0$.

First, the counts in either direction satisfy
$$
f_w(u)\longrightarrow (1-u)/2\qquad(s_0<u<1).
$$
We already have the pointwise lower limit from §2. For every $a>s_0$ with $a<1$, the integral on $(a,1)$ has upper limit at most $P_0/2-\int_{s_0}^a (1-u)/2\,du$. This follows by using (5) with lower endpoint $s_0+\eta<a$, subtracting the integral up to $a$ with Fatou, and letting $\eta\downarrow0$. This is precisely $\int_a^1(1-u)/2\,du$. Monotonicity then gives the claimed convergence as in §2.

Temporarily use all primes of $w$ with $\nu_p(w)>x^{s_0+\eta}$ for fixed $0<\eta<A_0$, and put $a_p=(\log\nu_p(w))/y-s_0$ and $t_p=(\log p)/y$. The count convergence shows that these $a_p$ with weights $\log y/y$ converge in distribution as finite measures to $da/2$ on $[\eta,A_0]$. Indeed the masses of the tails from each interior threshold and the total mass converge, and $a_p\le A_0+O(1/y)$ since $\nu_p(w)=O(x)$. In particular
$$
\frac{\log y}{y}\sum_{a_p>\eta}a_p\ \longrightarrow\ \frac{A_0^2-\eta^2}{4}.
$$
The corresponding sum with $t_p$ instead of $a_p$ is $\sum_{a_p>\eta}\log p/H$ and has upper limit at most $P_0/2$ by the divisibilities used in (5). Moreover $a_p\le t_p+o(1)$ uniformly, by $s_w\le s_0$. Since the normalized count is bounded for fixed $\eta$, we obtain
$$
\limsup\frac{\log y}{y}\sum_{a_p>\eta}|t_p-a_p|\le\eta^2/4. \tag{7}
$$
Replacing $a_p\phi(a_p)$ by $t_p\phi(t_p)$ in the normalized sum therefore has a cost tending to zero as $\eta\downarrow0$. For bounded Lipschitz $\phi$ this follows from (7) and the uniform bound on $a_p$. For bounded continuous $\phi$ approximate on $[0,A_0+1]$ by bounded Lipschitz functions of the same supremum bound and use (7) to bound the weighted tail with $t_p>A_0+1$ by $O(\eta^2)$ in the upper limit.

For each choice of $w$, extending from $a_p>\eta$ to $a_p>0$ adds at most $(\eta^2/4+o(1))H$ in log weight, using the same divisibilities and $C_k=P_0/2$. Consequently the two disjoint lists before imposing the extra restrictions in $\mathcal P_w$ already exhaust $\log g$ up to $o(H)$. It follows that $\log(g/\operatorname{rad}(g))=o(H)$. Hence removing primes with $\nu_p(w')\ne1$ costs $o(H)$ in log weight. We may also omit 2, 3 and primes of $T$, since $\log T=o(H)$ at saturation by $3\ell\ge 2\lim(\log T/H)+2P+bI(s)$ in PR 104. Every remaining prime in these lists is coprime to $c_ic_j$ since it divides $m$ and is at least 5. Thus $4W=T^2g^2c_ic_j$ gives $\nu_p(W)=2$ automatically. Taking $\eta\downarrow0$ proves (6).

## 4. All fixed discrepancies from doubling

For any fixed integer $d\ge0$, let $J_{\{k\}}(\{-d,\ldots,d\})$ be the product of the full powers $p^w\Vert m$ with $|w-2r|\le d$, where $r=\nu_p(n)$. Then
$$
\log J_{\{k\}}(\{-d,\ldots,d\})=o(H).
$$
Indeed $w\le(2+d)\min(r,w)$ by matching, and these primes are outside both sets $\mathcal P_n,\mathcal P_m$ for large $M$. By §3 the total log of the prime powers in $g$ outside those sets is $o(H)$, including repeated factors. This proves the claim.
