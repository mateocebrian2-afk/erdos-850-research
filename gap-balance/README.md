# Erdős #850 | Exact doubling and the two neighboring exponents

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and ran the checks. Independent mathematical review is pending.

## 1. One configuration, with arbitrary Pell indices

Let $M>N\ge3$ be integers. At each shift $h=-1,0,1$ let $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors. Fix consecutive shifts $i<j$ and let $k$ be the remaining shift. Define
$$
\begin{gathered}
\Delta=M-N,\quad g_h=\gcd(X_h,Y_h),\quad T=\frac{2\Delta}{g_{-1}g_0g_1},\quad
F_h=Y_h/\gcd(Y_h,X_h^2),\quad Z=F_iF_j,\\
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y.
\end{gathered}
$$
Logs are natural and the estimates concern sufficiently large $M$. For $p\mid Y_h$ put $r_{p,h}=\nu_p(X_h)$ and $w_{p,h}=\nu_p(Y_h)$. For a finite set of integers $S$ write
$$
J(S)=\prod_{h=i,j}\prod_{\substack{p\mid Y_h\\w_{p,h}-2r_{p,h}\in S}}p^{w_{p,h}} .
$$
We count the **full upper prime powers**. For instance $J(\{0\})$ is the part with exact doubling, and $J(\{-1,0,1\})$ includes a discrepancy of one on either side. An empty product equals one.

**Theorem A.** Fix an integer $d\ge1$ and $0\le \xi\le1$. Suppose along a sequence of matches
$$
\log J(\{-d,\ldots,d\})\le x^{\xi+o(1)} .
$$
Then, with $K_d=1+d/2$, we propose
$$
\boxed{\log Z-\tfrac23\log T\ \ge\
\left[\min\left\{
\frac{b(K_d+b)}{3(K_d+2b)},\
c_0+\frac{d(1-\xi)^2}{6}
\right\}-o(1)\right]H,\qquad
c_0=\frac{b(1+b)}{3(1+2b)}.} \tag{1}
$$

| Product input | $b$ | Earlier $c_0$ | $d=1$, $\xi\le3/4$ | $d=2$, $\xi\le2/3$ |
|---|---:|---:|---:|---:|
| Pastén, $8/3$ | $3/8$ | $11/112$ | $5/48$ | $19/176$ |
| Proposed $5/3$ | $3/5$ | $8/55$ | $7/45$ | $13/80$ |

In particular, at $\log Z/H\to c_0$ one must have
$$
\log J(\{-1,0,1\})=x^{1-o(1)}. \tag{2}
$$
This specifies an exponent on a logarithmic scale. It does not assert that the indicated factors occupy a fixed fraction of $\log(Y_iY_j)$.

**Individual version.** Even if we only bound the part of $J(\{-d,\ldots,d\})$ from **one** specified member of the pair, (1) holds with $d$ replaced on its right side by $D_d=\min(d/2,2+b)$, including in $K_d$. For $d=1$, $\xi\le8/11$ this gives $13/128$ or $37/245$ in the two rows. For $d=2$, $\xi\le3/4$ this gives $5/48$ or $7/45$. See (12a).

At $\log Z/H\to c_0$, write $J_{\{h\}}$ for the same product at a single shift, including $k$. We obtain the simultaneous restriction
$$
\boxed{\begin{aligned}
\log J_{\{h\}}(\{-1,0,1\}) &= x^{1-o(1)} &&(h=i,j),\\
\log J_{\{k\}}(\{-1,0,1\}) &= o(H).
\end{aligned}}
$$

**Theorem B.** With the proposed $5/3$ input, it is possible to omit the entire class $w=2r-1$. We obtain the smaller but strict improvement
$$
\boxed{\log J(\{0,1\})\le x^{8/11+o(1)}
\quad\Longrightarrow\quad
\log Z-\frac{162}{241}\log T
\ \ge\ \left(\frac{3120}{21449}-o(1)\right)H.} \tag{3}
$$
Indeed $3120/21449-8/55=8/1179695$. At $\log Z/H\to8/55$ the argument also gives
$$
\log J(\{0,1\})\ge x^{1-\sqrt{41/605}-o(1)}. \tag{4}
$$
The exponent here is approximately $0.739676$, strictly larger than $8/11$.

**Deleting primes.** Statements (1)–(4) and the individual version of (1) remain true if the products $J$ omit any set $\mathcal E$ of primes, varying with the match, for which
$$
\sum_{p\in\mathcal E}\log(2\log p)=o(y).
\tag{5}
$$
For example one may delete $o(y/\log y)$ primes with $\log p\le y^{10}$. Section 5 gives a quantitative result for larger exceptional sets.

These statements include the case of six fundamental Pell units. They require neither a second configuration with the same ratio nor a nontrivial index. They leave open a single configuration with large contributions from the indicated prime powers.

### Related results in this revision

* [Exact doubling and excess one](TAILS.md) gives a tradeoff between the product of **distinct** doubled primes at one position and the full doubled powers at the other. It also examines how many primes with $w=2r+1$ are needed if the doubled powers are small.
* [The third position](THIRD.md) describes the two groups of large multiplicities at the remaining shift, including their distribution by prime size at the limiting coefficient.
* [Finite local prescriptions](LOCAL.md) establishes that arbitrary finite prescriptions of doubling and other changes can coexist with $T=1$ and all six indices one. It corrects a remark on integrality in PR 105. The examples fail global matching.

## 2. Inputs and notation

We use [PR 104, §§2–4](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md), in particular the real and local threshold estimates and the product inequality there. For $b=3/8$ the analytic sources are [H. Pastén, Theorems 2.1 and 2.5](https://arxiv.org/pdf/2312.03566#page=3). For $b=3/5$ we additionally use the [restricted valuation product estimate](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md) following [R. Zhang's preprint](https://ryzfsu.github.io/html/abc-valuation-product-5over3/). That step and the applications remain subject to independent review.

Put
$$
\begin{gathered}
n=X_k,\quad m=Y_k,\quad g=g_k,\quad c_h=g_h/\gcd(g_h,Y_h/g_h),\quad c_*=c_i c_j,\\
R=\Delta^2/(Y_iY_j),\quad W=ZR,\quad Q=Z-W,\quad
A_h=ZX_h^2/Y_h\quad(h=i,j),\quad U=A_i,\quad V=A_j .
\end{gathered}
$$
Since $Y_i,Y_j$ are coprime, $Z$ is exactly the reduced denominator of $0<R<1$. We have
$$
4W=T^2 g^2 c_*<4Z,\qquad V-U=Q,\qquad
A_h=F_{h'}c_h(X_h/g_h)^2 ,
$$
where $h'$ denotes the other member of the pair. The quotient $T$ is a positive integer since the three gcds divide $\Delta$ with overlap at most 2. For $r=r_{p,h},w=w_{p,h}$,
$$
\nu_p(F_h)=(w-2r)_+,\qquad \nu_p(c_h)=(2\min(r,w)-w)_+ .
\tag{6}
$$
Here $z_+=\max(z,0)$. The displayed factorizations give $\gcd(U,V)=1$ and $\operatorname{rad}(UVQ)\le Z\operatorname{rad}(Z)\operatorname{rad}(c_*)$, where $\operatorname{rad}$ denotes product of distinct primes.

Since $T^2<4Z$, it suffices to study $\log Z=O(H)$ for (1) and (3). Pass to limits for the logarithms of $Z,T,g,c_*$ divided by $H$, denoted by $\ell,\tau,P,C$, and write
$$
L_Z=\lim\frac{\log(Z/\operatorname{rad}(Z))}{H},\qquad
L_c=\lim\frac{\log(c_*/\operatorname{rad}(c_*))}{H}.
$$
For an entry $a$ among $n,m,U,V,Y_i,Y_j$ put
$$
f_a(u)=\frac{\log y}{y}\#\{p:\nu_p(a)>x^u\},\quad 0<u<1,\qquad
s_a=\lim\max\left(0,\max_{p\mid a}\frac{\log(\nu_p(a)/p)}{y}\right).
$$
All $s_a$ lie in $[0,1]$ after passage to subsequences. The earlier estimates for the four entries $n,m,U,V$ give, for any two distinct slots among these four,
$$
\liminf(f_a(u)+f_{a'}(u))\ge1-u,\qquad
\liminf f_{a'}(u)\ge (s_a-u)_+ .
\tag{7}
$$
For $s=\max(s_n,s_m)$, integrating above $s$ for $n,m$ and applying the product estimate to $U+Q=V$ gives
$$
\begin{aligned}
2P&\ge(1-s)^2,\qquad \ell\ge 2\tau+2P+C,\\
3\ell&\ge 2\tau+2P+L_c+L_Z+
 b\liminf\int_0^1(f_U+f_V)\,du .
\end{aligned} \tag{8}
$$
This is the calculation of PR 104, (5)–(7), retaining both radical losses. In particular $2\ell+C-L_c-L_Z$ is an upper bound on the upper limit of the normalized log radical of $UVQ$.

## 3. Two estimates with no radical bound on the upper entries

**Local transfer.** Put $v=\max(s,s_{Y_i},s_{Y_j})$. Then
$$
\liminf f_U(u),\ \liminf f_V(u)\ \ge (v-u)_+ .
\tag{9}
$$
Only a maximizing prime of $Y_h$ needs consideration. If $v=s_{Y_h}>0$, choose $p$ with $e=\nu_p(Y_h)=p x^{v+o(1)}$. Thus $\log p=O(y)$ and $e$ dominates every fixed power of $H$. Since $Z\Delta^2=WY_iY_j$, $\nu_p(\Delta)\ge e/2-O(H)$. The two identities
$$
U-W=V-Z=(Z+W)Y_i-2Z\Delta,\qquad
U+Z=V+W=(Z+W)Y_j-2Z\Delta
$$
give nonzero rational targets for $U,V$ of height $O(H)$ with relative error of valuation at least $e/2-O(H)$. Apply the [local threshold estimate, §3](../gap-height/README.md) to each target. Its radical assumption is on $U$ or $V$, both of which have log radical $O(H)$. This proves (9).

**Real estimate with a group of primes removed.** Let $S$ contain zero. Discard a set $\mathcal E$ of primes dividing $J(S)$ and let $J_{\rm rem}$ be the product in $J(S)$ left after deletion. Suppose
$$
\log J_{\rm rem}\le x^{\xi+o(1)},\qquad
\pi=\lim\frac1y\sum_{p\in\mathcal E}\log(2\log p)<\infty .
$$
Let $f_{\rm out}(u)$ count with normalization $\log y/y$ the primes in $Y_iY_j$ **outside** $J(S)$ with exponent greater than $x^u$. For $\xi<u<1$ we have
$$
\liminf f_{\rm out}(u)\ge(1-u-\pi)_+ . \tag{10}
$$
In the ratio $Y_j/Y_i$ keep each prime of $\mathcal E$ as one generator. Their number is $o(y)$, since the weights are positive and tend to infinity with $p$. More explicitly, for any fixed $K>0$ only finitely many primes have weight below $K$, and the count of all others is at most the total weight divided by $K$. Divide by $y$ and then let $K\to\infty$. Keep individually also the $l$ primes counted in $f_{\rm out}(u)$. By (6), primes outside $J(S)$ divide $Z c_*$, so their log sum is $O(H)$. Group everything else into a single rational generator of logarithmic height $O(H x^u)$, including the whole contribution of $J_{\rm rem}$. A trivial generator can be omitted.

The negative log distance from 1 of the ratio is $\log Y_i=x+o(1)$. Apply Pastén's Theorem 2.1(i) to the indicated generators and use arithmetic-geometric mean for the $l$ heights. Taking logs gives
$$
(1-u-\pi-o(1))y\ \le\ l\log(K H/l)+O(\log y)
$$
with fixed $K$ and the zero convention at $l=0$. Indeed the logarithm of the cost from the exceptional prime heights and their constant factors is at most $\pi y+o(y)$. For any $0<c<1-u-\pi$, the right side is at most $(c+o(1))y$ if $l\le cy/\log y$, by monotonicity on this interval. This proves (10).

**Converting counts to log sums.** For $a$ among the six entries, a prime with exponent $e$ contributes $(\min(y,\log e)-uy)_+/H$ to the integral of $f_a$ from $u$ to 1. For fixed $u>s_a$ this is at most $\log p/H$ eventually by the definition of $s_a$. The same statement holds on any restricted list of primes. We apply Fatou's lemma first with thresholds raised by fixed $\eta>0$ and then let $\eta\downarrow0$, interpreting all empty intervals as zero.

## 4. Proof of Theorem A

Take $S=\{-d,\ldots,d\}$. For any fixed $u>0$ a prime of $Y_h$ with $w>x^u$ has $r\le w$ eventually. Otherwise (6) gives $\nu_p(c_h)=w$, contradicting $\log c_h=O(H)$. Consequently $\nu_p(Z c_*)=|w-2r|$ there, by coprimality across positions. If counted outside $J(S)$, it contributes at least $d\log p$ to the sum of the two log radical losses in (8). Integrate (10) above $\max(v,\xi)$ as in §3 to obtain
$$
L_c+L_Z\ \ge\ \frac d2(1-\max(v,\xi)-\pi)_+^2 .
\tag{11}
$$
From (7) and (9) the integral in (8) is at least
$$
I(v)=\int_0^1\max(1-u,2v-2u)\,du=\tfrac12\big(1+(2v-1)_+^2\big).
$$
Since $v\ge s$, this yields
$$
3\ell-2\tau\ge(1-v)^2+bI(v)+\tfrac d2(1-\max(v,\xi)-\pi)_+^2 .
\tag{12}
$$
For $K>0$, the minimum of $K(1-v)^2+b I(v)$ on $[0,1]$ is $b(K+b)/(K+2b)$, attained only at $(K+b)/(K+2b)$ by differentiation. Set $\pi=0$ as in (5). For $v\ge\xi$ use $K=1+d/2$, and for $v<\xi$ use $K=1$ and keep the last constant in (12). This gives (1). At $\ell=c_0$ it rules out any fixed $\xi<1$. The upper bound $\log J(S)\le2x+o(1)$ gives (2).

### An estimate at either position separately

For one fixed $h=i$ or $j$, retain only the factors from $Y_h$ in $J(S)$, denoting that product by $J_{\{h\}}(S)$. Use $S=\{-d,\ldots,d\}$ and assume the log of the remaining product after deletion is at most $x^{\xi+o(1)}$. Put
$$
D_d=\min(d/2,2+b).
$$
We will obtain
$$
3\ell-2\tau\ \ge\ (1-v)^2+bI(v)+\frac{D_d}{2}(1-\max(v,\xi)-2\pi)_+^2 .
\tag{12a}
$$
This proves the individual version of (1) with $d$ replaced by $D_d$ on the right, by exactly the same minimization for $\pi=0$.

Write $f$ for the count of primes of $Y_h$ outside $J_{\{h\}}(S)$, normalized as in (10). For each $a=n,m,U,V$ we have
$$
\liminf(f(u)+f_a(u))\ge 1-u-\pi\quad (u>\xi).
$$
Indeed $a/Y_h$ approximates respectively $\beta=1-\sqrt R$, $1$, $Z\beta^2$, $Z\beta^2$ with relative error at most $\exp(-x+O(H))$. Use $\Delta=\sqrt R\sqrt{Y_iY_j}$, $Y_i,Y_j,m=M+O(1)$ and $\beta\ge1/(2Z)$. The targets are of degree at most two and height $O(H)$. The irrational targets cannot equal the ratios since $Y_iY_j$ is nonsquare, and $m\ne Y_h$. Apply the real argument of (10) to the ratio divided by its target, grouping the inverse target with the low powers. If a retained prime occurs also in $a$, generate its combined power using the same generator. The additional list from $a$ has log radical $O(H)$ by §2 and contributes to the count through $f_a$.

In (8) keep $2\int_s^1(f_n+f_m)$ for $2P$ in the limiting sense, as permitted by the prime cost in §3 and the disjointness of high primes dividing $g$. Use $b\int_0^1(f_U+f_V)$ as before. In addition $L_c+L_Z$ pays $d\int_{\max(v,\xi)}^1 f$ by the same reasoning as in (11). All these integrals are used with fixed positive cutoffs first, on a common subsequence. The product estimate holds along every subsequence, so it bounds the upper limit of the product integral as well.

At each $u>\max(v,\xi)$ put $z_0=1-u$. Along any subsequence realizing the pointwise lower limit of the combined integrand, extract limits of the five counts in $[0,\infty]$. For finite limits let $F$ be the limit of $f(u)$. Each of the two pair sums is at least $\max(z_0,2z_0-2\pi-2F)$ by (7) and the four mixed estimates. The gain over the baseline $(2+b)z_0$ is at least
$$
(2+b)(z_0-2\pi-2F)_+ +d F\ \ge\ D_d(z_0-2\pi)_+ .
$$
For an infinite count the combined lower bound is automatic. On the other intervals retain the separate baselines in (8)–(9). Applying Fatou to the combined sum gives (12a), using $(1-s)^2\ge(1-v)^2$. In particular, if $\ell=c_0$ and $\pi=0$, the only possibility is $\xi=1$ separately at each position. The third position has the opposite behavior by the [last part of the third-position argument](THIRD.md).

## 5. Proof of Theorem B and quantitative deletion

Now let $S=\{0,1\}$, and define
$$
t=\max(v,s_U,s_V),\qquad A=1-s,\quad B=1-t,\quad z=1-\xi .
$$
Thus $A\ge B$. For a high prime of $Y_h$ outside $J(S)$, either $w<2r$ so it divides $c_h$, or $w\ge2r+2$ so it contributes at least $\log p$ to the loss in $L_Z$. We can count another disjoint set against $C$. A high prime of $A_h$ divides $X_h/g_h$ by its factorization in §2. By matching it divides $c_h$ and $\nu_p(c_h)=\nu_p(Y_h)$. This is $O(H)$, so the prime cannot be counted at any fixed positive threshold for $Y_h$. It is absent from $Y_{h'}$ as well.

Integrate $f_U+f_V$ above $t$ using (7), and $f_{\rm out}$ above $\max(t,\xi)$ using (10). The disjointness just proved gives
$$
C+L_Z\ \ge\ B^2/2+\tfrac12\big(\min(B,z)-\pi\big)_+^2 .
\tag{13}
$$
For the product bound, $\liminf(f_U+f_V)\ge\max(1-u,s+t-2u)$. If $t=v$ this follows from (7) and (9). Otherwise one entry receives $t-u$ from the other by (7), and the other receives at least $s-u$. Integration gives at least $[1+(1-A-B)_+^2]/2$.

Let $\pi=0$. Add $q$ copies of $\ell\ge 2\tau+2P+C$ to the last line of (8), using $0\le q\le1$ so $qL_Z$ is available. By (13),
$$
(3+q)\ell-2(1+q)\tau\ge
(1+q)A^2+\tfrac q2\big(B^2+\min(B,z)^2\big)
+\tfrac b2\big(1+(1-A-B)_+^2\big). \tag{14}
$$
Put $a=(A+B)/2$. For weights $\alpha\ge\beta\ge0$, $\alpha A^2+\beta B^2\ge(\alpha+\beta)a^2$ since $A\ge B$. When $B\le z$ use $K=1+2q$ as the coefficient of $a^2$. When $B>z$ use $K=1+3q/2$ and retain $qz^2/2$. Minimize as in §4 with $v=1-a$. For $b=3/5$, $q=1/80$ and $\xi=8/11$, the two lower bounds for $\ell-162\tau/241$ are
$$
\frac{3120}{21449},\qquad
\frac{3011739}{20704310}>\frac{3120}{21449}.
$$
This proves (3). The use of $q$ is only a choice of rational weights.

**At the earlier limit.** Let $\ell=c_0$. From (8) and the strict minimum in §4 we obtain $s=(1+b)/(1+2b)>1/2$, $\tau=L_c=L_Z=0$, $P=(1-s)^2/2$, and $C=\ell-2P$. For the last equality, if the bound on $C$ had slack, the radical bound $2\ell+C-L_c-L_Z$ before (8) would give a strictly stronger inequality. Also $t=s$, since otherwise the integral lower bound $[1+(s+t-1)^2]/2$ strictly exceeds $I(s)$. In particular $v=s$.

For any subset $\mathcal E$ of primes dividing the indicated product, let $\pi$ be as in §3 and let $\xi$ bound the remaining part of that product. For $S=\{-1,0,1\}$, (11) gives
$$
\pi\ge1-\max(s,\xi).
$$
For $S=\{0,1\}$ use (13) instead to get
$$
\pi\ge 1-\max(s,\xi)-\sqrt{2(C-P)} .
$$
For $b=3/5$, $2(C-P)=41/605$ and $1-s=3/11>\sqrt{41/605}$. With (5) this proves (4). In particular even without an upper bound on the radical of the doubled part, taking $\mathcal E$ to be **all** the primes of $J(\{0,1\})$ gives
$$
\liminf\frac1y\sum_{p\mid J(\{0,1\})}\log(2\log p)
\ \ge\ \frac3{11}-\sqrt{41/605}.
$$
The inequalities apply by subsequences, and are automatic for infinite $\pi$. A single very large prime could account for the last bound. The [companion proof](TAILS.md) gives actual counts under the additional conditions specified there.

## 6. Reproduction and limits

Run `python3 check.py` in this directory with Python 3 and SymPy. The [checker](check.py) and [output](check.log) cover the numerical bounds, identities, valuation cases and one local example. They cannot establish the analytic estimates. Review is particularly requested of the grouping step in (10), the two disjoint prime lists in (13) and the transition from (13) to (14).

No effective height threshold or solution of Erdős #850 is claimed. In particular these results allow exact doubling to occur on a very large part of each upper entry.
