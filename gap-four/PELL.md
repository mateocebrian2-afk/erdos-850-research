# Erdős #850 | Small fundamental units and individual multiplicities

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and ran the checks. Independent mathematical review is pending.

## 1. Statement

Use [the notation of the four-term note](README.md), **now allowing any pair** $i<j$. Thus $N<M$ are matching centers, $X_h=N+h$, $Y_h=M+h$, $Z=F_iF_j$ with $F_h=Y_h/\gcd(X_h^2,Y_h)$, $y=\log\log M$, $H=y^2/\log y$ and $x=\log M$. Let $D$ be the squarefree part of $Y_iY_j$, so $Y_iY_j=Dv^2$. The product is never a square, since its factors are consecutive integers or their product is $M^2-1$. Write $\varepsilon_D>1$ for the least totally positive unit greater than one of the full integer ring of $K=\mathbb Q(\sqrt D)$, at the positive real embedding.

**Theorem.** For any fixed $D$, or more generally if $\log D=o(y)$, we have

$$
\boxed{\log Z\ge(4-o(1))H.} \tag{1}
$$

For a consecutive pair with $D=2$, this improves to $(5-o(1))H$. The prime sets in the entries are allowed to vary. The earlier coefficient for unrestricted pairs was $11/112$. This note uses an additional hypothesis on the upper pair.

Here is a version that separates the two costs. On sequences with $\log Z=O(H)$ pass to limits

$$
\ell=\lim\frac{\log Z}{H},\quad
\tau=\lim\frac{\log T}{H},\quad
\delta=\lim\frac{\log D}{H},\quad
\alpha=\lim\frac{\log\max(1,\log\varepsilon_D)}{y}.
$$

Then $0\le\alpha\le1$ and, with $J=(1-\alpha)^2+(1-3\alpha)_+^2$,

$$
\boxed{\ell-2\tau\ge\max\{3J/2,\ 2J-\delta\}.} \tag{2}
$$

In fact for a consecutive pair with $D=2$ we obtain $\ell-2\tau\ge5$. The restriction $\log Z=O(H)$ is used for the estimates retaining $2\tau$. For (1) without that term it suffices to study exactly such sequences, by contradiction.

## 2. The unit and the four entries

Put $d=j-i$, $a=i-k$, $b=j-k$, $n=X_k$, $m=Y_k$, $\Delta=M-N$, $R=\Delta^2/(Y_iY_j)$, $\lambda=\sqrt R$. Then

$$
\theta=\frac{Y_i+Y_j+2\sqrt{Y_iY_j}}d=\varepsilon_D^r,\qquad r\ge1 .
$$

Indeed the conjugate is $\theta^{-1}$ and the trace is integral, including when $d=2$. Both embeddings are positive, and minimality of $\varepsilon_D$ gives the asserted power by division. Since $\log\theta=x+O(1)$ we get $\alpha\le1$ and $r=O(x)$ by the uniform lower bound on the trace of a nontrivial totally positive quadratic unit greater than one.

We work with $L=\log(16Z)=O(H)$ and the four entries $w=n,m,U,V$ of [the return argument, §2](../gap-return/README.md). Recall that $g=g_k$, $A_h=ZX_h^2/Y_h$, $G=\gcd(A_i,A_j)$, $U=A_i/G$, $V=A_j/G$. The following properties are useful.

* $dZR$ is integral, $G\le2Z$, $T^2g^2c_ic_j=4ZR<4Z$ and $c_hY_h=F_h g_h^2$. Thus $D$ is the squarefree part of $Zc_ic_j$, so $\delta$ is bounded.
* Each $w$ has $\log w=x+O(H)$ and $\log\operatorname{rad}(w)=O(H)$. All primes of $nm$ divide $g$ by matching.
* $A_h=F_{h'}c_h a_h^2$ for the other shift $h'$ of the pair and $\operatorname{rad}(a_h)\mid c_h$.

The following expansions are exact.

$$
\begin{aligned}
4\theta m &= d\theta^2-2(a+b)\theta+d,\\
4\theta n &= d(1-\lambda)\theta^2-2(a+b)\theta+d(1+\lambda),\\
4\theta A_i &= dZ\big((1-\lambda)\theta-(1+\lambda)\big)^2,\\
4\theta A_j &= dZ\big((1-\lambda)\theta+(1+\lambda)\big)^2 .
\end{aligned} \tag{3}
$$

Use $4Y_i=d(\theta+\theta^{-1}-2)$, $4Y_j=d(\theta+\theta^{-1}+2)$ and $4\Delta=d\lambda(\theta-\theta^{-1})$. All coefficients in (3) have absolute logarithmic height $O(H)$ since $\lambda\in K$, $0<R<1$ and $dZR$ is an integer. In particular every entry is a Laurent polynomial $\kappa_w\theta+\mu_w+\nu_w\theta^{-1}$ with coefficients in $K$ of height $O(H)$ and $\kappa_w\nu_w\ne0$.

## 3. Real estimates for each entry

For $0<u<1$ let $f_w(u)=(\log y/y)\#\{p:\nu_p(w)>\exp(uy)\}$. In addition to the pair bounds $\liminf(f_n+f_m),\liminf(f_U+f_V)\ge1-u$ from [the real approximations](../gap-height/README.md), we have separately

$$
\liminf f_w(u)\ge(1-\alpha-u)_+. \tag{4}
$$

Indeed $w/(\kappa_w\theta)$ differs from 1 by at most $\exp(-x+O(H))$. Equality to 1 is impossible for large $M$, since the absolute norm of $\kappa_w\theta$ is $\exp(O(H))$ and that of $w$ is $w^2$. Apply [Pastén, Theorem 2.1(i), quoting Evertse–Győry](https://arxiv.org/pdf/2312.03566#page=3) with the primes of exponent above $\exp(uy)$, the **single separate generator** $\varepsilon_D$, and the product of the remaining prime powers divided by $\kappa_w$. The last generator has height $O(H\exp(uy))$. A torsion factor can be omitted modulo torsion. The cost of the unit in the logarithm of the height product is at most $(\alpha+o(1))y$.

Explicitly, with $l$ primes above the threshold, their heights sum to $O(H)$ and the quotient has height $O(x)$. The arithmetic-geometric mean inequality therefore gives

$$
(1-u-\alpha-o(1))y\le O(\log y)+l\log(C H/l),
$$

with the last term zero at $l=0$. As in [the threshold lemma, §3](../gap-height/README.md), $l\le c y/\log y$ along a subsequence for any fixed $0<c<1-u-\alpha$ contradicts this inequality. This proves (4).

## 4. Local estimates with one factor of the prime

We need the following uniform assertion for primes $p\ge5$ of any of the four entries, with $e=\nu_p(w)$.

$$
\log e\le\log p+(\alpha+o(1))y . \tag{5}
$$

There is no need to count 2 and 3, since their normalized contribution is $O(\log y/y)$. Also $e=O(x)$ so we may assume $\log p\le2y$, and $e>H^2$ since otherwise the assertion is immediate. Extend the valuation to an algebraic closure of $\mathbb Q_p$ with $\nu_p(p)=1$, choosing an embedding of $K$. Since $\theta$ is a unit, factoring the corresponding quadratic in (3) gives a nonzero root $\beta$ of height $O(H)$ with

$$
\nu_p(\theta-\beta)\ge e/2-O(H).
$$

Indeed the leading coefficients and their inverses have logarithmic height $O(H)$ and bounded degree. The same holds for the roots by the elementary height inequalities for a quadratic. In particular $\beta$ is a local unit, $\beta\ne\theta$, and $[K(\beta):\mathbb Q]\le4$.

Write $\varepsilon=\varepsilon_D$. The order $h$ of its residue is at most $p+1$. At split or ramified primes this follows from the residue field $\mathbb F_p$, and at inert primes conjugation is Frobenius and the norm is one. Since $\beta$ has the **same residue as $\varepsilon^r$**, the least positive exponent sending both $\varepsilon$ and $\beta$ to 1 in the residue field equals $h$, even after a field extension.

**Independent case.** If $\varepsilon,\beta$ are multiplicatively independent, use [Bugeaud and Laurent, Théorème 3, pp. 3–4](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4) with exponents $r,1$. Use the theorem with its parameter $g=h$, before the coarser substitution by the size of the residue group in Corollaire 1. Their parameter $D$ is the absolute degree divided by the residue degree, between 1 and 4 here. Their two logarithmic height parameters can be chosen as $1+\log\varepsilon+\log p$ and $1+\operatorname{ht}(\beta)+\log p$, where $\operatorname{ht}$ is absolute logarithmic height. Thus the logarithm of their $b'$ is at most $O(y)$ and the squared maximum in their bound is $O((1+y)^2)$. Their estimate gives

$$
\nu_p(\varepsilon^r-\beta)
\ll \frac{ph}{(p-1)(\log p)^4}
(1+y)^2(1+\log\varepsilon+\log p)(1+H+\log p)
\le p\exp((\alpha+o(1))y).
$$

This proves (5) in the independent case.

**Dependent case.** Suppose $\beta^b=\varepsilon^a$ with integers $b>0,a$ (local notation), so $\beta$ is an algebraic unit. Put $L'=K(\beta)$, $d'=[L':K]\le2$. The square of its relative norm is a totally positive unit $\varepsilon^j$ with $|j|\log\varepsilon=O(H)$. Taking norms in the dependence shows $bj=2d'a$. Therefore $\beta^{2d'}\varepsilon^{-j}$ is a root of unity of bounded order $l$ by the degree bound. Then $A=l(2d'r-j)$ is positive for large $M$, $\log A=O(y)$, and

$$
\nu_p(\theta/\beta-1)\le\nu_p(\varepsilon^A-1).
$$

As $h\mid A$, the last valuation is $\nu_p(\varepsilon^h-1)+\nu_p(A/h)$. This follows by binomial expansion since the first valuation is at least $1/2>1/(p-1)$ in the quadratic field. The first term is $O(h\log\varepsilon/\log p)$ by the nonzero integer norm of $\varepsilon^h-1$, and the second is $O(y)$. This proves (5) also in this case.

## 5. Integrating the estimates

Take limits $P,C$ of $\log g/H,\log(c_i c_j)/H$ on a further subsequence. Omit 2 and 3 from the counts, which preserves all their limiting lower bounds. By (5), for fixed $\eta>0$ the integral of each count over $(\alpha+\eta,1)$ charges at most $\log p/H$ to each counted prime, for all sufficiently large $M$, interpreting empty integration intervals as zero. Indeed its contribution is at most $(\log e-(\alpha+\eta)y)_+/H$. For $n,m$ those primes divide $g$ and cannot be counted twice, because $\log g=O(H)$. For $U,V$ the primes are distinct by coprimality and divide $c_i c_j$ by §2, since their exponents exceed any constant multiple of $H$.

Fatou's lemma and $\eta\downarrow0$, using both real bounds, give

$$
P,\ C\ \ge\ \int_\alpha^1\max(1-u,2(1-\alpha-u))\,du
=\tfrac12\big((1-\alpha)^2+(1-3\alpha)_+^2\big)=J/2 .
$$

In fact $C+\delta\ge J$. For the odd counted primes of $U,V$, $p\mid c_i c_j$ implies $p\nmid Z$, since $F_h,c_h$ are coprime at each position and the two positions can share only the prime 2. Hence their exponents in $c_i c_j$ are even unless they divide $D$. This counts each such $\log p$ twice against $\log(c_i c_j)+\log D$. Finally $\ell\ge2\tau+2P+C$ by §2, proving (2).

If $\log D=o(y)$, then $\delta=0$ and $\alpha=0$. Here is an elementary justification of the latter. For a convergent $P_j/Q_j$ of $\sqrt D$ we have $0<|P_j^2-DQ_j^2|\le 3\sqrt D$ by the convergent error bound. Also $Q_{j+1}\le(2\sqrt D+1)Q_j$ by comparing $|P_j/Q_j-\sqrt D|\ge1/((2\sqrt D+1)Q_j^2)$ with $1/(Q_jQ_{j+1})$. Among the first $O(D^{3/2})$ convergents two have the same signed norm $m_0$ and the same two coordinates modulo $|m_0|$, by counting the at most $2\sum_{b\le3\sqrt D}b^2$ choices. The quotient of the larger $P_j+Q_j\sqrt D$ by the smaller lies in $\mathbb Z[\sqrt D]$ by conjugating the denominator and reducing modulo $|m_0|$. It is a totally positive unit greater than one. Thus $\log\varepsilon_D=O(D^{3/2}\log(2D))$, which suffices. Now $J=2$ and (1) follows.

## 6. An extra entry for consecutive positions with $D=2$

Let $h$ be the member of the pair nearest $k$ and $l$ the other. Since $Y_h,Y_l$ are coprime, write $Y_h=d_h z_h^2$, $Y_l=d_l z_l^2$ with $d_h d_l=2$, $\gcd(z_h,z_l)=1$. Then

$$
m=2Y_h-Y_l=d_l m_+m_-,\qquad m_\pm=d_h z_h\pm z_l>0.
$$

Their gcd divides $2d_h$, and both have logarithm $x/2+O(1)$ as $d_h z_h/z_l\to\sqrt2$. Consider $w=m_+^2,m_-^2$ in place of $m$. Both have logarithm $x+O(1)$ and support dividing $g$. They have Laurent expansions of exactly the type used in §§3–4, since

$$
m_\pm^2=d_hY_h+Y_l/d_l\pm 2d_h\sqrt{Y_iY_j/2}.
$$

In fact $Y_h,Y_l$ have leading and trailing coefficients $1/4$ in $\theta$, and the square root on the right is $(\theta-\theta^{-1})/(4\sqrt2)$. The two outer coefficients of the expansion are nonzero since $d_h+1/d_l=3d_h/2$ and $3/2\ne\sqrt2$. Thus (4) and (5) apply separately to both squares. For odd primes above any fixed positive threshold the two lists are disjoint and neither can overlap the list for $n$, since any such overlap would force $\log g$ larger than $O(H)$. Consequently $P\ge3\int_0^1(1-u)\,du=3/2$, while $C\ge2$ by §5. This proves $\ell-2\tau\ge5$ for this case.

## 7. Consecutive pairs near the previous limit

Theorem B of [the four-term note](README.md) comes with a constraint on the fundamental unit. If $\log Z/H\to11/112$, then

$$
\log\varepsilon_D\ge(\log M)^{11/14-o(1)} .
$$

Indeed (5) holds also at the fixed primes 2 and 3. For them apply [Pastén, Theorem 2.1(ii)](https://arxiv.org/pdf/2312.03566#page=3) directly to $\theta/\beta$ with generators $\varepsilon_D,\beta$, omitting torsion. The degree is bounded by four, so the local norm is bounded and the estimate is $\nu_p(1-\theta/\beta)\ll(1+y)(1+H)(1+\log\varepsilon_D)$. This quotient has positive height eventually since $\theta$ has height asymptotic to $x/2$ and $\beta$ has height $O(H)$. Thus $s_n,s_m\le\alpha$ on every convergent subsequence. Equation (8) of the four-term note forces $s_n=s_m=11/14$ in the limit.

The size of the squarefree part itself is forced in the same limit. We claim

$$
\frac{\log D}{H}\longrightarrow\frac{59}{392}.
$$

Indeed $s=11/14$ in the limit. Write $I=(1+(2s-1)^2)/2$. The [earlier radical bounds](../gap-return/README.md) for $\rho=\operatorname{rad}(UV(V-U))$ give

$$
\tfrac38 I\le\liminf\frac{\log\rho}{H}
\le\limsup\frac{\log\rho}{H}\le 3\ell-2\tau-2P,\qquad
P\ge(1-s)^2/2.
$$

At $\ell=11/112$ this forces $\tau=0$, $P=9/392$ and equality throughout. But $\operatorname{rad}(Zc_ic_j)\le\sqrt{Zc_ic_j D}$ prime by prime, so $\rho\le 2Z\sqrt{Zc_ic_j D}\le4Z^2\sqrt D/(Tg)$. Hence $3\ell-2P\le2\ell-P+\delta/2$, giving $\delta\ge 2\ell-2P$. The opposite inequality follows from $D\le Zc_ic_j\le4Z^2/(Tg)^2$. Substitution proves the claim.

There is also a rational factorization constraint. For consecutive positions let $a=i-k$, $b=j-k$, so $ab=2$. In [the five forms of the return argument, §7](../gap-return/README.md) the two quadratic entries are $P_m=bR-az^2$ and $P_n=bR-az^2-Rz$. Splitting here means having rational roots. The discriminants are $8R$ and $R(R+8)$.

* If $P_m$ splits, then $2R$ is a square, equivalently $D=2$, handled above.
* If $P_n$ splits, even with no bound on $D$, then $\log Z\ge(21/200-o(1))H$.

For the second assertion, every odd $p\mid c_i c_j$ has $\nu_p(R)>0$. Indeed at its unique position $h$ we have $\nu_p(c_h)=2\nu_p(g_h)-\nu_p(Y_h)>0$, and $\nu_p(\Delta)\ge\nu_p(g_h)$. Hence $\nu_p(R+8)=0$, so $\nu_p(R)$ and thus $\nu_p(c_h)$ are even. This gives $\operatorname{rad}(c_i c_j)\le\sqrt{2c_i c_j}$. For the primitive triple $U+(V-U)=V$ of [the common-difference argument](../gap-height/README.md), keeping this saving gives

$$
\rho\le2Z\operatorname{rad}(Z)\operatorname{rad}(c_i c_j)\ll Z^{5/2}/(Tg).
$$

Take $s=\max(s_n,s_m)$ in [the notation of the four-term note, §3](README.md). As in [the return argument, §4](../gap-return/README.md), the integrated count of $U,V$ is at least $(1+(2s-1)_+^2)/2$ in the limit, and $P\ge(1-s)^2/2$. Pastén's product bound on this primitive triple therefore gives

$$
\tfrac52\ell-\tau\ge\tfrac3{16}(1+(2s-1)_+^2)+(1-s)^2/2\ge21/80,
$$

where the minimum occurs at $s=7/10$. This proves the assertion. Consequently, in the range of Theorem B of the four-term note, neither quadratic can split over the rationals for large matches. This leaves the case of two irreducible quadratics open.

## 8. Checks and limitations

Run `python3 check.py` in this directory. [Code](check.py) · [Output](check.log). The computations check the displayed algebra and selected instances. The real and local estimates use the cited theorems and require mathematical review. No numerical threshold for the height or unrestricted solution is claimed.
