# A third quadratic field for two consecutive shifts

27 December 2026 · Proposed partial result for Erdős #850

## 1. Statement

Let $M>N\ge3$ be integers with $\operatorname{rad}(X_h)=\operatorname{rad}(Y_h)$ at $h=-1,0,1$, where $X_h=N+h$, $Y_h=M+h$. Take consecutive shifts $i<j$ and let $k$ be the remaining shift. Write
$$
\begin{gathered}
\Delta=M-N,\quad g_h=\gcd(X_h,Y_h),\quad T=2\Delta/(g_{-1}g_0g_1),\quad
F_h=Y_h/\gcd(Y_h,X_h^2),\quad Z=F_iF_j,\\
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y.
\end{gathered}
$$
Consider a hypothetical sequence of matches with $\log Z=O(H)$, allowing both original Pell indices to equal one. Form
$$
D_*=\operatorname{sf}(X_iX_jY_iY_j),\qquad K_*=\mathbb Q(\sqrt{D_*}),
$$
where $\operatorname{sf}$ keeps primes of odd exponent. We show $D_*>1$ eventually. Thus the fields of the lower and upper pairs are distinct and $K_*$ is the third quadratic subfield of their compositum. Let $\epsilon_*>1$ be the least totally positive unit greater than one at the indicated real embedding of the full integer ring of $K_*$. Put
$$
E=\log\epsilon_*,\qquad
\gamma=\lim\min\left(1,\frac{\log\max(1,E)}{y}\right),\qquad
u=\min(\gamma,11/14)
$$
after passing to a subsequence. We obtain
$$
\boxed{\begin{aligned}
\log Z-2\log T&\ge\left(\tfrac32(1-\gamma)^2-o(1)\right)H,\\
\log Z-\tfrac23\log T&\ge
\left(\frac{(1-u)^2}{3}+\frac{1+(2u-1)_+^2}{16}-o(1)\right)H .
\end{aligned}} \tag{1}
$$
The second coefficient is $11/112+(7/12)(11/14-\gamma)_+^2$ for $\gamma\ge1/2$. Consequently, at the limiting value $\log Z/H\to11/112$,
$$
\boxed{\log\epsilon_*\ge x^{11/14-o(1)}.} \tag{2}
$$
For each fixed $\zeta>0$, any $p\ge5$ at $h=i,j$ with $\max(\nu_p(X_h),\nu_p(Y_h))>x^{\gamma+\zeta}$ must eventually satisfy
$$
\nu_p(X_h)\equiv\nu_p(Y_h)\pmod 2. \tag{3}
$$
For example, in the case $\gamma=11/14$, above this threshold exact doubling forces the lower exponent to be even, and either neighboring exponent forces it to be odd. These conclusions use the earlier $8/3$ valuation-product bound only, with no $5/3$ hypothesis. They leave open a large mixed regulator.

## 2. The crossed products and a norm-one number

Write $n=X_k$, $m=Y_k$, $g=g_k$, $S=i+j-2k=\pm3$, $W=Z\Delta^2/(Y_iY_j)$ and $Q=Z-W$. The elementary reductions in [PR 104, §2](../gap-product/README.md) give
$$
0<W<Z,\quad W\in\mathbb Z,\quad T^2g^2c_ic_j=4W,\quad
c_h=g_h/\gcd(g_h,Y_h/g_h),\quad \log n=x+O(H).
$$
Here integrality of $W$ also follows from $\gcd(\Delta^2,Y_h)=\gcd(X_h^2,Y_h)$ and coprimality of $Y_i,Y_j$. Set
$$
a=\frac{X_iY_j}{g_i g_j},\qquad b=\frac{X_jY_i}{g_i g_j},\qquad
d=b-a=\frac{\Delta}{g_i g_j}=\frac{Tg}{2}.
$$
The integers $a,b$ are coprime. Indeed a prime dividing the entries at one shift is absent at the other by matching and consecutivity, and the two quotients at that shift are coprime. We have $\log d=O(H)$, $\log\Delta=x+O(H)$ by the identity defining $W$, and $\log a,\log b=x+O(H)$. Define
$$
\eta=\frac{(\sqrt b+\sqrt a)^2}{d},\qquad
\eta^{-1}=\frac{(\sqrt b-\sqrt a)^2}{d}.
$$
Then $\log\eta=x+O(H)$ and $d\eta^{\pm1}$ are algebraic integers. If $D_*=1$, then $d\eta^{-1}$ would be a positive rational integer tending to zero. This proves $D_*>1$ eventually. The conjugate of $\eta$ is its inverse. In general $\eta$ has denominators, even when both original indices equal one. We use the exact identities
$$
\begin{aligned}
\eta+\eta^{-1}&=4X_iX_j/\Delta+2(X_i+X_j)
=4Y_iY_j/\Delta-2(Y_i+Y_j),\\
(\eta-1)^2&=4\eta\,a/d,\qquad (\eta+1)^2=4\eta\,b/d.
\end{aligned} \tag{4}
$$

## 3. Local estimate without a squared regulator

Normalize all finite valuations by $\nu_p(p)=1$. For $5\le p\le M+1$, let $r_p$ be the order of the residue of $\epsilon_*$ at a chosen place over $p$. Then $r_p\le p+1$, by the norm-one property at inert primes and by reduction to $\mathbb F_p$ otherwise. If $p$ ramifies in $K_*$, conjugation acts trivially on residues, so $r_p\le2$.

Assume $E\le x$ and let $\beta\ne0$ have bounded degree and absolute logarithmic height $h(\beta)=O(H)$, possibly depending on the match and the prime. For $\alpha=\eta/\beta$ with $\nu_p(\alpha-1)>0$ we claim
$$
\nu_p(\alpha-1)\ll r_p(1+E)H^{O(1)}. \tag{5}
$$
Here $h(\alpha)\asymp x$ by (4) and the height bounds on $\eta,\beta$. In particular $\alpha$ is nontorsion.

Suppose first that $\alpha,\epsilon_*$ are multiplicatively independent. For $a',b'\in\mathbb Z$ we have
$$
h(\alpha^{a'}\epsilon_*^{b'})\le
|a'\log\eta+b'E|+C_0H|a'| . \tag{6}
$$
The two archimedean logarithms of $\eta^{a'}\epsilon_*^{b'}$ are opposites, and multiplying it by $d^{|a'|}$ makes it integral. The factor involving $\beta$ costs at most $|a'|h(\beta)$. Choose the fixed $C_0$ large enough and at least one.

Apply Minkowski's second theorem on the unit square $[-1,1]^2$ to the lattice
$$
(a',b')\longmapsto (a'\log\eta+b'E,\ C_0 H a')
$$
of determinant $C_0 H E$. We obtain two independent integer vectors $(a_j',b_j')$, $j=1,2$, whose image sup norms $L_j$ satisfy $L_1 L_2\le C_0 H E$. Each $L_j$ is bounded below by an absolute positive constant, since $E\ge\log((3+\sqrt5)/2)$. It follows that $|a_j'|,|b_j'|\le x^{O(1)}$ and the two numbers $z_j=\alpha^{a_j'}\epsilon_*^{b_j'}$ have $h(z_j)\le2L_j$. Their residues are powers of the residue of $\epsilon_*$, even in the extension containing $\beta$.

Writing $D'=a_1'b_2'-a_2'b_1'\ne0$ gives
$$
\nu_p(\alpha-1)\le\nu_p(\alpha^{D'}-1)
=\nu_p(z_1^{b_2'}-z_2^{b_1'}).
$$
When both exponents are nonzero, invert bases as needed and apply [Bugeaud–Laurent, Théorème 3, pp. 3–4](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4). The bases remain independent, the degree is bounded and the common order parameter is at most $r_p$. Using $\log A_j=1+2L_j+\log p$ in that theorem, its maximum is $O(1+y+\log p)$, including the term $10\log p/D$ in the notation of that theorem. The exponents are polynomially bounded in $x$. Its upper bound is
$$
\ll \frac{p r_p}{(p-1)(\log p)^4}(1+y+\log p)^2
 (1+2L_1+\log p)(1+2L_2+\log p)
\ll r_p(1+E)H^{O(1)}.
$$
The last inequality uses $L_1 L_2\ll HE$, the positive lower bound for each $L_j$ and cancellation of up to four powers of $\log p$ against the denominator. This uses the order parameter before the substitution in Corollaire 1. If $b_j'=0$, then $z_j=\alpha^{a_j'}$ with $a_j'\ne0$, so $\nu_p(\alpha-1)\le\nu_p(z_j-1)\ll 1+h(z_j)$ by the product formula in bounded degree, which suffices as well.

In the dependent case some nonzero power of $\alpha$ is a power of $\epsilon_*$. Thus $\alpha$ is an algebraic unit. Put $L=K_*(\beta)$ and $t=[L:K_*]$. The square of the norm of $\alpha$ down to $K_*$ equals $\epsilon_*^j$ with $0<|j|\ll x/E$. Taking norms in the power relation shows that $\alpha^{2t}\epsilon_*^{-j}$ is a root of unity of bounded order $l$. Therefore
$$
\nu_p(\alpha-1)\le\nu_p(\epsilon_*^{|j|l}-1)
=\nu_p(\epsilon_*^{r_p}-1)+\nu_p(|j|l/r_p).
$$
Here $r_p\mid |j|l$ and the starting valuation in the quadratic field is at least $1/2>1/(p-1)$, justifying binomial lifting. The first term is $O(1+r_p E)$ by the nonzero rational integer norm, and the second is $O(y)$. This proves (5).

## 4. Using both members of the third position

We claim uniformly for $p\ge5$ that
$$
\nu_p(n),\ \nu_p(m),\ \nu_p(X_h),\ \nu_p(Y_h),\ \nu_p(A_h)
\ \le\ p\,x^{\gamma+o(1)},\qquad
A_h=ZX_h^2/Y_h,\quad h=i,j. \tag{7}
$$
There is nothing to show when $\gamma=1$, since all logarithms of these integers are $O(x)$. Otherwise $E\le x$ eventually.

If $e=\nu_p(n)>H^2$, then $\nu_p(\Delta)=O(H)$ since $\gcd(n,\Delta)=g$. The relation
$$
Q\Delta^2-W(2n+S)\Delta-W(n^2+Sn+2)=0
$$
shows that $Q\Delta^2-SW\Delta-2W$ has valuation at least $e$. If $e=\nu_p(m)>H^2$ instead, use $Z\Delta^2=W(m^2+Sm+2)$ so $Z\Delta^2-2W$ has valuation at least $e$, again with $\nu_p(\Delta)=O(H)$. In each case factoring the corresponding quadratic gives a nonzero root $\lambda$ of height $O(H)$ with
$$
\nu_p(\Delta-\lambda)\ge e/2-O(H).
$$
Use the first line of (4), with $X_iX_j=n^2+Sn+2$ in the first case and $Y_iY_j=m^2+Sm+2$ in the second. Then $\eta+\eta^{-1}$ is within valuation $e/2-O(H)$ of $B=8/\lambda+2S$ or $B=8/\lambda-2S$, respectively. Both $\nu_p(\eta)$ and $\nu_p(\eta^{-1})$ are at least $-\nu_p(d)=-O(H)$. Factoring $\eta^2-B\eta+1$ now yields a root $\beta$ of degree at most four and height $O(H)$ with
$$
\nu_p(\eta/\beta-1)\ge e/4-O(H).
$$
Indeed $|\nu_p(\beta)|\ll H$ by bounded degree and height. Applying (5) proves the first two bounds of (7), with the smaller exponents absorbed into $x^{o(1)}$.

For $h=i,j$ set $v=\nu_p(X_h)$, $w=\nu_p(Y_h)$. If $v\ne w$ then $|v-w|$ is the exponent of $p$ in exactly one of $a,b$ by coprimality, so $p\nmid d$ and $\nu_p(\eta)=0$. Use the appropriate sign in (4) and (5) with $\beta=\pm1$ to get
$$
|v-w|\ll r_p(1+E) H^{O(1)}. \tag{8}
$$
Also $\nu_p(c_h)=(2\min(v,w)-w)_+$ and $\log c_h=O(H)$, so $\max(v,w)\le2|v-w|+O(H)$. This proves (7) for both entries and hence for $A_h$ as $\log Z=O(H)$. An odd difference makes $p$ ramify in $K_*$, since it is absent at the other consecutive shift. Thus $r_p\le2$ in that case, proving (3).

## 5. Integrating the estimates

Use [PR 104, §§2–3](../gap-product/README.md) with $b=3/8$, which uses [Pastén, Theorems 2.1 and 2.5](https://arxiv.org/pdf/2312.03566#page=3). Let $\ell,\tau,P,C$ be subsequential limits of the logs of $Z,T,g,c_ic_j$ divided by $H$. Put $U=A_i$, $V=A_j$. They are coprime, since a prime of $Y_i$ can divide $V$ only through $Z$, in which case $w>2v$ at $i$ and $U$ is a unit there. The same holds with the shifts exchanged, and matching excludes other common primes.

For $f_L(t)=(\log y/y)\#\{p:\nu_p(L)>x^t\}$ the earlier real bounds give
$$
\liminf(f_n(t)+f_m(t)),\quad \liminf(f_U(t)+f_V(t))\ \ge 1-t,\qquad 0<t<1.
$$
Omitting 2 and 3 costs $o(1)$. By (7), integrating above $\gamma+\eta_0$ for fixed $\eta_0>0$ costs at most $\log p/H$ for each prime eventually. The two high lists for $n,m$ are disjoint and divide $g$ by matching and $\log g=O(H)$. The two high lists for $U,V$ are disjoint and divide $c_i c_j$ by $A_h=F_{h'}c_h(X_h/g_h)^2$ with $h'$ the opposite shift and $\operatorname{rad}(X_h/g_h)\mid c_h$. Fatou's lemma followed by $\eta_0\downarrow0$ gives
$$
P,\ C\ge(1-\gamma)^2/2.
$$
Thus $\ell\ge2\tau+2P+C$ yields the first inequality of (1).

Let $s$ be the larger of the two limiting maxima of $\max(0,\log(\nu_p(L)/p)/y)$ over primes dividing $L=n,m$, as in PR 104, allowing 2 and 3. Its equations (5) and (7) give $2P\ge(1-s)^2$ and
$$
3\ell-2\tau\ge2P+\tfrac3{16}\big(1+(2s-1)_+^2\big)
\ge(1-v)^2+\tfrac3{16}\big(1+(2v-1)_+^2\big),
\qquad v=\min(s,\gamma).
$$
This avoids any assumption on the maxima at 2 or 3. The right side as a function of $v$ is strictly convex, with minimum at $11/14$ on $[0,1]$. Minimizing instead on $[0,\gamma]$ proves the second inequality of (1) and hence (2). The arguments impose no bound on the indices of either original pair.

## 6. Residue orders at the third position

For every $p\ge5$ dividing $g$, the mixed field splits at $p$. In fact $X_iX_jY_iY_j\equiv(X_iX_j)^2\not\equiv0\bmod p$ by $p\mid n,m$ and the shift differences. Thus $r_p\mid p-1$, with the same order at both places by conjugation. Write
$$
R_g=\prod_{\substack{p\ge5\\p\mid g}}r_p,\qquad
R_c=\prod_{\substack{p\ge5\\p\mid c_ic_j}}r_p.
$$
Each prime is used just once, and the orders need not be coprime. We have
$$
\boxed{\liminf\frac{\log R_g}{H},\quad
\liminf\frac{\log R_c}{H}\ \ge\ \frac{(1-\gamma)^2}{2}.} \tag{9}
$$
This is immediate at $\gamma=1$. Otherwise the proof of (7) gives the stronger upper bound $r_p x^{\gamma+o(1)}$ for the five exponents there. Repeat the two integrations of §5, now charging $\log r_p/H$ per prime. This proves (9).

If $\ell=11/112$, equality in the last minimization of §5 forces $s=11/14$ and $P=(1-11/14)^2/2=9/392$ by the same minimization with $v=s$. If also $\gamma=11/14$, (9) now gives
$$
\log(g/R_g)=o(H).
$$
Every summand $\nu_p(g)\log p-\log r_p$ for $p\ge5$ is nonnegative. Hence for each fixed $\zeta>0$ the primes $p\ge5$ of $g$ with $r_p\le p^{1-\zeta}$ have total log $o(H)$, since each costs at least $\zeta\log p$. The same negligible weight holds for primes of multiplicity at least two in $g$. This sharp-order conclusion uses **both** limiting equalities.
