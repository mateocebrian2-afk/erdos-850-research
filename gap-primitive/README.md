# Erdős #850 | Four more Pell units and primes with doubled multiplicity

27 December 2026 · Proposed results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed this argument and ran the checks. Independent mathematical review is pending.

## 1. Statements

Let $M>N\ge3$ be integers. For each shift $h=-1,0,1$, suppose that $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors. Fix consecutive shifts $i<j$ and let $k$ be the remaining shift. Define
$$
\begin{gathered}
\Delta=M-N,\qquad g_h=\gcd(X_h,Y_h),\qquad F_h=Y_h/\gcd(Y_h,X_h^2),\\
T=2\Delta/(g_{-1}g_0g_1),\qquad Z=F_iF_j,\qquad
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y.
\end{gathered}
$$
Logs are natural and the estimates concern sufficiently large $M$. For entries $l<l+d$ of one triple, $d=1,2$, put
$$
\Theta(l,l+d)=\frac{2l+d+2\sqrt{l(l+d)}}d=\epsilon^a .
$$
The product under the radical is nonsquare. The unit has norm one and integral trace $4l/d+2$. Here $\epsilon>1$ is the least totally positive unit greater than one at the indicated real embedding in the full quadratic integer ring. Call $a$ the index of the pair. For an unordered pair sort the entries first.

The original index $r$ is that of $Y_i,Y_j$. We study four **other** indices, those of
$$
\{X_k,X_i\},\quad\{X_k,X_j\},\quad\{Y_k,Y_i\},\quad\{Y_k,Y_j\}.
$$
The results below apply in particular when $r=1$.

**Theorem A.** If at least one of the four other indices exceeds 1, or its field admits a unit of norm $-1$, then
$$
\boxed{\log Z\ge\tfrac23\log T+(c_1-o(1))H.} \tag{1}
$$
Here $c_1>c_0$, the corresponding earlier coefficient. Thus at $\log Z/H\to c_0$ all four indices must equal 1 eventually and none of their fields admits a unit of norm $-1$. There is no restriction on how quickly the indices may grow.

| Valuation product input | $b$ | Earlier $c_0$ | New $c_1$ under the hypothesis | Gain |
|---|---:|---:|---:|---:|
| Pastén, $8/3$ | $3/8$ | $11/112$ | $377/3832$ | $9/53648$ |
| Proposed $5/3$ input | $3/5$ | $8/55$ | $55/377$ | $9/20735$ |

For a bounded nontrivial index, an even index or a norm $-1$ unit, $c_1$ can be replaced by $25/248$ and $19/125$ respectively in the two rows.

**Theorem B.** Put
$$
B_h=\prod_{\substack{p\mid Y_h\\\nu_p(Y_h)=2\nu_p(X_h)}} p \qquad(h=i,j).
$$
Empty products are one. We propose the unconditional-in-the-indices inequalities
$$
\begin{aligned}
\log Z+\tfrac12\log B_h&\ge\log T+(3b/8-o(1))H \quad(h=i,j),\\
\log Z+\tfrac12\log(B_iB_j)&\ge\log T+(3b/4-o(1))H.
\end{aligned} \tag{2}
$$
At $\log Z/H\to c_0$ we obtain the stronger necessary limits below. All three columns give lower bounds for the indicated lower limits.

| $b$ | $\log\operatorname{rad}(Y_h)/H$ | $\log B_h/H$ for each $h$ | $\log(B_iB_j)/H$ |
|---|---:|---:|---:|
| $3/8$ | $549/1568$ | $331/1568$ | $431/784$ |
| $3/5$ | $306/605$ | $149/484$ | $481/605$ |

These are bounds on products of distinct primes. They do not give a lower bound tending to infinity on the number of such primes. The [companion note](REPRESENTATIONS.md) relates them to the fundamental unit itself when $r=1$ and proves an exact separation for representations of the associated Pell equation in two specified residue classes.

### Inputs and scope

The first row throughout uses [H. Pastén, Theorems 2.1 and 2.5](https://arxiv.org/pdf/2312.03566#page=3). The second row additionally requires the $5/3$ product estimate discussed in the [CM appendix of PR 104](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md), following preprint work of R. Zhang. The coefficient $8/55$ and calculations using it have this dependency. The local argument in §4 uses Bugeaud and Laurent. Neither theorem excludes an isolated match or proves that a limiting sequence exists.

## 2. Common inputs

We state the precise consequences of [PR 104, §§2–5](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md) used below. Write
$$
\begin{gathered}
n=X_k,\quad m=Y_k,\quad g=g_k,\quad R=\Delta^2/(Y_iY_j),\quad
c_h=g_h/\gcd(g_h,Y_h/g_h),\\
A_h=ZX_h^2/Y_h,\qquad U=A_i,\quad V=A_j.
\end{gathered}
$$
For consecutive shifts $\gcd(U,V)=1$. Indeed $A_h=F_{h'}c_h(X_h/g_h)^2$ for the other member $h'$ of the pair, $F_h$ is coprime to $c_h X_h/g_h$, and the two upper supports are disjoint. We have
$$
c_hY_h=F_hg_h^2,\quad T^2g^2c_ic_j=4ZR<4Z,\quad V-U=Z(1-R),\quad \operatorname{rad}(nm)\mid g.
$$
Here $T$ is integral since the three gcds divide the difference and only the endpoints can share a factor, at most 2. For (1) and (2) it suffices to study $\log Z=O(H)$ since $T^2<4Z$. All four entries $w=n,m,U,V$ then have log size $x+O(H)$ and log radical $O(H)$.

Write $f_w(u)=(\log y/y)\#\{p:\nu_p(w)>\exp(uy)\}$ for $0<u<1$. Pass to subsequential limits $\ell,\tau,P,C$ for the logs of $Z,T,g,c_ic_j$ divided by $H$ and set
$$
s_w=\lim\max(0,\max_{p\mid w}\log(\nu_p(w)/p)/y),\qquad s=\max(s_n,s_m).
$$
For distinct entries the previous real and local transfers give
$$
\liminf(f_w(u)+f_{w'}(u))\ge 1-u,\qquad
\liminf f_{w'}(u)\ge (s_w-u)_+ . \tag{3}
$$
In particular $f_U+f_V$ has lower limit at least $\max(1-u,2s-2u)$. The product estimate on $U+(V-U)=V$ yields
$$
3\ell-2\tau\ge2P+b\liminf\int_0^1(f_U+f_V)\,du. \tag{4}
$$
Indeed the radical is at most $2Z^2 c_i c_j\le8Z^3/(Tg)^2$, and the integral charges at most $\log e/H$ per exponent $e$. Throughout, deleting 2 and 3 from the counts costs $o(1)$.

For any fixed $\delta>0$, the integral of $f_n+f_m$ above $s+\delta$ is paid by $\log g/H$. Each prime counted there divides $g$, and contributes at most $\log p/H$ by the definition of $s_w$. No prime is counted on both sides since $\log g=O(H)$. The argument in §5 will also use a second copy of $\log p$ when $p^2\mid g$.

## 3. A real estimate from any nontrivial odd index

Select one of the four auxiliary pairs and write its entries as $w,w+a$, with $w=n$ or $m$ and $a=h-k$ for $h=i$ or $j$. Put $d=|a|$ and $\sigma=\operatorname{sgn}(a)$, so the trace of its unit $\Theta$ is $4w/d+2\sigma$. In what follows write $j_0$ for this auxiliary index, so $\Theta=\epsilon^{j_0}$. Take a subsequence on which
$$
\gamma=\lim\frac{\log j_0}{y}\in[0,1].
$$
Indeed $\log\Theta=x+O(H)$ and $\log\epsilon$ is bounded away from zero.

Suppose $j_0$ is odd and $j_0\ge3$. Then
$$
\liminf f_w(u)\ge(1-2\gamma-u)_+. \tag{5}
$$
Only $\gamma<1/2$ needs proof. Set $t=\operatorname{Tr}\epsilon$ and $B=t-2\sigma$. Let $P_j$ be the integral trace polynomials, with $P_0=2$, $P_1=X$ and $P_{j+1}=XP_j-P_{j-1}$. Then
$$
4w/d=P_{j_0}(t)-2\sigma,\qquad B\mid 4w/d
$$
by evaluating at $2\sigma$. Also $\log B=\exp((1-\gamma+o(1))y)$. The following identity is exact:
$$
\frac{4w/d}{B^{j_0}}=
\frac{(1-\sigma\epsilon^{-j_0})^2}{(1-\sigma\epsilon^{-1})^{2j_0}} .
$$
The ratio is greater than one for $\sigma=1$ and smaller than one for $\sigma=-1$. Its distance to 1 is $O(j_0/\epsilon)$, since $j_0/\epsilon\to0$. Its negative log distance is therefore at least $\exp((1-\gamma-o(1))y)$.

Apply the archimedean estimate [Pastén, Theorem 2.1(i)](https://arxiv.org/pdf/2312.03566#page=3) to this rational ratio. Its height is $O(x)$ and its primes all divide $2w$. Keep as individual generators the $l$ primes of $w$ above the threshold and the prime 2. Combine all other powers in the ratio into a single generator. Its height is $O((j_0+1)H\exp(uy))$ since $\nu_p(B)\le\nu_p(w)$ for odd primes. Torsion can be omitted. Using the arithmetic-geometric mean for the $l$ prime heights, whose sum is $O(H)$, gives
$$
(1-\gamma-o(1))y\le (\gamma+u+o(1))y+l\log(C_1 H/l)
$$
with a constant $C_1$ and the usual zero convention. This proves (5) as $H=y^2/\log y$. Both losses of $\gamma$ have been included.

## 4. A local estimate in the opposite direction

Let $w'$ be the other entry of $n,m$. Consider primes $p\ge5$ at which $E=\nu_p(w')>H^2$ and $\nu_p(w)=1$. We claim uniformly
$$
\log E\le(1-\gamma+o(1))y. \tag{6}
$$

The role of the common difference is essential. Put $a_1=i-k$, $a_2=j-k$. The equation
$$
(m-n)^2=R(m+a_1)(m+a_2)
$$
implies $\nu_p(F(w))\ge E$ for the following polynomial with integer coefficients, depending on which side is large:
$$
F(L)=\begin{cases}
Z[L^2-R(L+a_1)(L+a_2)],& w=m,\\
Z[L^2-Ra_1a_2],& w=n .
\end{cases}
$$
In fact these are the two specializations obtained by setting $w'=0$, and $ZR$ is integral. Both have nonzero leading coefficient and logarithmic coefficient size $O(H)$. Substitute $L=d(X+X^{-1}-2\sigma)/4$ into $F$ and multiply by $16X^2$. The resulting integral quartic has nonzero constant and leading terms and the same logarithmic size bound. At $\Theta$ its valuation is at least $E$, since $\Theta$ is a unit. Thus some nonzero root $\beta$ of degree at most four and height $O(H)$ satisfies
$$
\nu_p(\epsilon^{j_0}-\beta)\ge E/4-O(H).
$$
Use any extension of the valuation with $\nu_p(p)=1$. Equality $\epsilon^{j_0}=\beta$ is impossible for large $M$ by height.

Since $p\mid w$ simply and $p\nmid a$, the prime ramifies in $K=\mathbb Q(\sqrt{w(w+a)})$. Conjugation is trivial in the residue field, so the residue order of $\epsilon$ divides two. The residue of $\beta$ equals that of $\epsilon^{j_0}$. These facts hold even when the field discriminant is large.

If the two numbers $\epsilon,\beta$ are multiplicatively independent, use [Bugeaud–Laurent, Théorème 3, p. 4](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4). The common residue order parameter is at most 2, the absolute degree at most 8, and $\log p=O(H)$ since $p\mid g$. Use exponents $j_0,1$ and logarithmic height parameters $1+\log\epsilon+\log p$ and $1+h(\beta)+\log p$. The logarithm of the exponent parameter is bounded above by $O(y+1)$. The theorem, keeping the small order before the coarser corollary, gives
$$
\nu_p(\epsilon^{j_0}-\beta)\ll(1+\log\epsilon)H^{O(1)}.
$$
Since $\log\epsilon=(x+O(H))/j_0$, this implies (6).

In the dependent case write $\beta^v=\epsilon^u$, $v>0$, so $\beta$ is an algebraic unit. Let $d'=[K(\beta):K]\le4$. The square of its relative norm is a totally positive unit $\epsilon^j$ with $|j|\log\epsilon=O(H)$. Taking norms gives $vj=2d'u$, so $\beta^{2d'}\epsilon^{-j}$ is a root of unity of bounded order $l$ by the degree bound. Then $A=l(2d'j_0-j)>0$ for large $M$ and $\log A=O(y)$. The closeness above is at most $\nu_p(\epsilon^A-1)$. If $h_0\mid2$ is the residue order, $h_0\mid A$, and binomial expansion gives
$$
\nu_p(\epsilon^A-1)=\nu_p(\epsilon^{h_0}-1)+\nu_p(A/h_0)\ll\log\epsilon+y .
$$
Here the initial positive valuation is at least $1/2>1/(p-1)$ and the first term is bounded using the nonzero integer norm. This proves (6).

It follows that, above $1-\gamma+\delta$ for fixed $\delta>0$, **every** prime $p\ge5$ counted for $w'$ must have $\nu_p(w)\ge2$ by matching. In the range also above $s+\delta$, we can therefore charge its log twice to $g$.

## 5. Integrating the two gains

For an odd index exceeding 1 put $A=1-s$ and $z=1-u$. For $u>s$ the integrand in (4), after using the first copy from $2P$, is bounded below by
$$
2(f_w+f_{w'})+b(f_U+f_V)\ge (2+b)z
$$
in the lower limit by (3). There are two improvements on disjoint ranges.

* For $z>4\gamma$, use $f_{w'}+f_U,f_{w'}+f_V\ge z$, $f_w+f_{w'}\ge z$ and (5). They give at least $2(1-b)z+2bz+2b(z-2\gamma)$, a gain of $b(z-4\gamma)$.
* For $z<\gamma$, (6) makes $2f_{w'}$ available once more. Now
$$
2(f_w+f_{w'})+2f_{w'}+b(f_U+f_V)
\ge(2+2b)z
$$
using the same mixed pairs and $b\le1$. This gains $bz$.

All pointwise inequalities here refer to lower limits of the indicated sums. For rigor in (4), first insert the integrals starting at $s+\delta$ and the extra copy starting at $\max(s,1-\gamma)+\delta$ inside the lower limit. Together those charges are at most $2\log g/H$ by §§2 and 4. Apply Fatou's lemma to the combined integrand and then send $\delta$ to zero. On $0<u<s$ use $b\max(1-u,2s-2u)$. The result is
$$
3\ell-2\tau\ge A^2+\tfrac b2(1+(2s-1)_+^2)
+\tfrac b2\left((A-4\gamma)_+^2+\min(A,\gamma)^2\right).
$$
The parenthesis is at least $A^2/17$ by minimizing at $\gamma=4A/17$ on $[0,A/4]$ and checking the rest. With $K=1+b/34$ this gives
$$
3\ell-2\tau\ge K(1-s)^2+\tfrac b2(1+(2s-1)_+^2)
\ge\frac{b(K+b)}{K+2b}.
$$
The minimum is at $s=(K+b)/(K+2b)$. For $\gamma=0$ we can use $K=1+b/2$.

### Squares and units of negative norm

If $j_0$ is even or if the field has a unit of norm $-1$, $\Theta$ is a square of a unit in the field. For the latter assertion use the quadratic unit theorem. The integral trace of the positive square root is either $2\sqrt{w/d}$ or $2\sqrt{(w+a)/d}$, by adding or subtracting its reciprocal.

If $4w/d$ is a square then every $p\ge5$ of $w$ has even exponent. The second gain in §5 applies everywhere above $s$, giving $K=1+b/2$. Otherwise $4w/d=t^2\pm4$ for some integer $t$. In this case $\liminf f_w(u)\ge1-u$. Indeed for $t^2-4$ use the ratio $(t-2)/(t+2)$, with negative log distance from 1 of size $x/2+O(H)$ and with odd prime divisors from $w$ only. For $t^2+4$ use $(t-2\mathrm i)/(t+2\mathrm i)$ in $\mathbb Q(\mathrm i)$. Each odd prime in $w$ splits, with a single prime ideal dividing $t-2\mathrm i$ and its conjugate dividing $t+2\mathrm i$. By unique factorization in the Gaussian integers use one generator $\pi/\bar\pi$ of height $O(\log p)$ for the ratio per such prime. The prime 2 and units cost a bounded number of fixed generators. In either case apply the fixed-degree archimedean argument of §3 with combined low height $O(H\exp(uy))$ and no growing exponent. Thus the first gain applies with $\gamma=0$. This completes Theorem A.

## 6. Counting primes at which the exponent doubles

For $h=i,j$ put $W_h=A_h$ and $a=h-k$. Since the supports match, comparison of exponents gives exactly
$$
\operatorname{rad}(Y_h)=B_h\,\operatorname{rad}(F_hc_h).
$$
Indeed at a prime with lower and upper exponents $v,w>0$ the exponent in $F_h$ is $(w-2v)_+$ and that in $c_h$ is $(2\min(v,w)-w)_+$. Both vanish exactly when $w=2v$.

Suppose $\log B_h=O(H)$ as well as $\log Z=O(H)$, so $\log\operatorname{rad}(Y_h)=O(H)$. For the three entries
$$
n,\quad W_h,\quad Y_h
$$
all pair sums of their counts have lower limit at least $1-u$. The first two were covered in (3). For the others use $n/m=1-\sqrt R+O(1/M)$ and $W_h/m=Z((1-\sqrt R)^2+O(1/M))$, with $Y_h=m+a$. Thus the ratios to $Y_h$ have relative errors $\exp(-x+O(H))$ or smaller from irrational targets of logarithmic height $O(H)$, since $ZR$ is integral and $Y_iY_j$ nonsquare. Apply [the real threshold lemma, §3](../gap-height/README.md).

The important point is that **all three lists of large exponents survive in the one equation** $n+a=X_h$. Indeed
$$
2\nu_p(X_h)=\nu_p(W_h)+\nu_p(Y_h)-\nu_p(Z).
$$
A prime above any fixed positive threshold for $Y_h$ cannot be above it for $W_h$. Otherwise if $\nu_p(X_h)>\nu_p(Y_h)$ then $\nu_p(c_h)=\nu_p(Y_h)$ is too large. If $\nu_p(X_h)\le\nu_p(Y_h)$ then $\nu_p(W_h)\le\nu_p(Z)+\nu_p(c_h)=O(H)$. High primes in either list therefore survive separately with at least half the exponent minus $O(H)$, and are disjoint from the high primes in $n$ outside 2. Divide the three terms by their gcd, which is at most 2, and move the sign of $a$ if necessary.

Pass to a limit $R_h=\lim\log\operatorname{rad}(Y_h)/H$. The product estimate on this primitive triple gives
$$
P+R_h\ge b\lim_{\delta\downarrow0}\liminf\int_\delta^1(f_n+f_{W_h}+f_{Y_h})\,du\ge3b/4. \tag{7}
$$
Indeed its radical divides $2g\operatorname{rad}(Y_h)$ and every high prime at $u+\delta$ survives at $u$ for large $M$. The last step sums the three pairwise bounds and divides by two. The number of primes tends to infinity by those bounds, with log maximum exponent $O(y)$ as required for the restricted $5/3$ estimate.

Write $L_h=\lim\log B_h/H$. Individually
$$
P+R_h\le P+L_h+\ell+C\le L_h+2\ell-2\tau-P.
$$
Adding the two estimates (7) instead gives
$$
3b/2\le2P+R_i+R_j\le L_i+L_j+2\ell-2\tau .
$$
These prove (2). If the left side in either claim of (2) after subtracting $\log T$ is bounded above on the $H$ scale, the required $\log Z$ and $\log B_h$ assumptions follow automatically from $T^2<4Z$.

### At the limiting coefficient

At $\ell=c_0$ the preceding note forces $\tau=0$, $s_n=s_m=s=(1+b)/(1+2b)$, $P=(1-s)^2/2$, and $C=\ell-2P$. The three counts in (7) each have lower limit at least $s-u$ when $u<s$. For $n,W_h$ this follows from $m$ in (3). For $Y_h$ at a maximizing prime of $m$ use $Y_h=m+a$ with the fixed nonzero target $a$ in [the local threshold lemma](../gap-height/README.md). Consequently
$$
R_h\ge R_*=\frac{3b}{4}(1+(2s-1)^2)-P.
$$
This remains true if $R_h$ diverges, by taking subsequences. For $h'$ the opposite member of the pair, §5 of PR 104 gives $\liminf\log c_{h'}/H\ge P/2$ already from the primes with simple upper exponent and a decrease. Thus
$$
L_h\ge R_*-(2\ell-2P)+P/2,\qquad
L_i+L_j\ge2R_*-(2\ell-2P).
$$
These yield the second table of §1.

## 7. Reproduction

Run `python3 check.py` in this directory using Python 3 and SymPy. The [checks](check.py) and [output](check.log) cover the constants, finite identities and the separate Pell calculation. They cannot certify the analytic estimates. Review is especially requested for the opposite-direction argument of §4 and the three large-exponent lists in §6.
