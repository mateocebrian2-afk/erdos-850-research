# Erdős #850 | Two ways to group the fourth term

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and ran the checks. Independent mathematical review is pending.

## 1. Statements

Let $M>N\ge3$ be integers. For $h=-1,0,1$ put $X_h=N+h$, $Y_h=M+h$ and suppose $X_h,Y_h$ have the same prime divisors at each position. We take a **consecutive** pair $i<j$ and write $k$ for the remaining endpoint. Define

$$
\begin{gathered}
\Delta=M-N,\quad g_h=\gcd(X_h,Y_h),\quad F_h=Y_h/\gcd(X_h^2,Y_h),\\
T=2\Delta/(g_{-1}g_0g_1),\quad Z=F_iF_j,\quad R=\Delta^2/(Y_iY_j),\\
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y.
\end{gathered}
$$

The logs are natural and the estimates concern sufficiently large $M$. Write $g=g_k$, $n=X_k$, $m=Y_k$ and

$$
a_h=X_h/g_h,\quad b_h=Y_h/g_h,\quad c_h=g_h/\gcd(g_h,b_h),\quad
B=4Z,\quad W=4ZR=T^2 g^2 c_i c_j,\quad S=i+j-2k=\pm3.
$$

The two positive integers studied here are

$$
L_N=(B+W)a_k+S W/g,\qquad L_M=(B-W)b_k-S W/g.
$$

For positive integers $l,E$ let $\mathcal R(l;E)=\prod_{p\mid l,\ p\nmid E}p$, with empty product 1. For $\sigma=N,M$ define

$$
E=6Tgc_ic_j Z(B^2-W^2),\quad
Q_\sigma=\mathcal R(L_\sigma;E),\quad
Q_\sigma^*=\mathcal R(L_\sigma;E\,Y_{-1}Y_0Y_1).
$$

**Theorem A.** The following bound holds for each of the two integers, with unrestricted prime sets and multiplicities.

$$
\boxed{\log\left(\frac{Z^2\min(Q_N,Q_M)}{T}\right)
\ge \left(\frac{153}{416}-o(1)\right)H.} \tag{1}
$$

In particular, if either $\log Q_\sigma=o(H)$ then
$\log Z\ge\tfrac12\log T+(153/832-o(1))H$. The coefficient $153/832$ is about $0.18389$. The dependence on $Q_\sigma$ matters.

**Theorem B.** If $\log Z/H\to 11/112$, the limiting case of [the bound for any pair](../gap-height/README.md), then simultaneously for $\sigma=N,M$,

$$
\boxed{\log Q_\sigma\ge(313/1568-o(1))H,\qquad
\log Q_\sigma^*\ge(5/1568-o(1))H.} \tag{2}
$$

More generally, whenever $\log Z/H\le11/112+1/100000$, both $\log Q_\sigma^*$ exceed $H/1000$ for all sufficiently large $M$. These primes divide none of the six original entries. The two sets of primes need not be disjoint from each other.

[The companion argument using Pell units](PELL.md) obtains a bound on $Z$ itself when the upper pair has a small fundamental unit. Neither argument uses a general abc inequality with a height exponent $1+\epsilon$. No existence of a limiting family, effective cutoff or resolution of #850 is asserted.

## 2. Two primitive triples

Since $g_h\mid\Delta$ with possible overlap only by 2 between the endpoints, $T$ is integral. Comparing prime exponents gives $c_hY_h=F_hg_h^2$ and $\operatorname{rad}(a_h)\mid c_h$ by matching. In particular $0<W<B$. By [the four-term identity (10)](../gap-return/README.md), writing

$$
B_1=(B+W)a_k,\quad B_2=2T c_i c_j a_i a_j,\quad B_3=(B-W)b_k,
$$

we have $B_3=B_1+B_2+S W/g$. Indeed $X_iX_j/\Delta=(1+1/R)\Delta-2m-S=2a_i a_j/(Tg)$. Thus

$$
L_N+B_2=B_3,\qquad B_1+B_2=L_M. \tag{3}
$$

Here $L_M>0$ immediately. For $S<0$ we have $k=1$ and $n\ge4$, so $(B+W)n>3W$, giving $L_N>0$ also.

Divide each triple by its common gcd. Its radical $\rho_\sigma$ satisfies

$$
\rho_\sigma\le 6(B\mp W)Tgc_ic_j Q_\sigma
\le 192\,\frac{Z^2 Q_\sigma}{Tg}. \tag{4}
$$

The minus sign goes with $N$. The second bound follows from $T^2g^2c_ic_j<4Z$. For the first bound, the two unmodified terms have all their primes among the divisors of $2(B\mp W)Tgc_ic_j$, since matching also gives $\operatorname{rad}(a_kb_k)\mid g$. We check that deleting the rest of $E$ in $Q_\sigma$ costs at most the factor 3.

For $p\ge5$ dividing $Z$, say $p\mid F_h$, put $r=\nu_p(X_h)$, $s=\nu_p(Y_h)$. Then $s>2r$, $\nu_p(\Delta)=r$ and $\nu_p(R)=2r-s=-\nu_p(Z)$. Thus $p\nmid W$ and $p\nmid g$. With $a=h-k$ and $b=h'-k$ for the other member $h'$ of the pair, $n\equiv m\equiv-a\pmod p$. Hence $gL_N\equiv Wb$ and $gL_M\equiv-Wb$ are both nonzero modulo $p$. Also if $p\ge5$ divides $B+W$ it cannot divide $W$, hence cannot divide $gL_N$. Similarly a prime $p\ge5$ dividing $B-W$ cannot divide $gL_M$. This proves (4).

If $p\mid Q_\sigma$ also divides an original entry, it divides some $Y_h$ for $h=i,j$, since all primes of $m$ divide $g$. Here $p\nmid F_h c_h$ forces $\nu_p(Y_h)=2\nu_p(X_h)$. Reducing $gL_N$ and $gL_M$ now gives respectively $-aB+bW$ and $-aB-bW$ modulo $p$. The two absolute shifts are 1 and 2, of the same sign. Consequently

$$
\frac{Q_N}{Q_N^*}\mid |(2W-B)(W-2B)|,\qquad
\frac{Q_M}{Q_M^*}\mid (2W+B)(W+2B). \tag{5}
$$

The exception $R=1/2$ is impossible for large matches. An odd prime of $m$ would divide $\Delta$ and neither $Y_i$ nor $Y_j$, contradicting $2\Delta^2=Y_iY_j$. But if $n,m$ are powers of 2, their ratio cannot approach $1-1/\sqrt2$ strictly between $1/4$ and $1/2$. Thus both ratios in (5) are $O(Z^2)$.

## 3. Quantities retained by each triple

In proving (1) it is enough to take sequences with $\log Z=O(H)$, since $T^2<4Z$. For a chosen $\sigma$ one may assume $\log Q_\sigma=O(H)$ as well. This reduction works also in (2) by (5). Use the four entries of [the return argument, §§2–4](../gap-return/README.md),

$$
A_h=ZX_h^2/Y_h,\quad G=\gcd(A_i,A_j),\quad
U=A_i/G,\quad V=A_j/G,\quad \mathcal W=(n,m,U,V).
$$

For $w\in\mathcal W$ write

$$
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>\exp(uy)\},\qquad
s_M(w)=\max\left(0,\max_{p\mid w}\frac{\log(\nu_p(w)/p)}{y}\right).
$$

Pass to a subsequence so $s_M(w)\to s_w\in[0,1]$ for all four entries. Order $n,m$ as $w_1,w_2$ with $s=s_{w_1}\ge t=s_{w_2}$. Similarly take limits $\ell,\tau,P,q_\sigma$ of the logs of $Z,T,g,Q_\sigma$, respectively, divided by $H$.

We use the following two inequalities, for distinct slots $w,w'$ and $0<u<1$.

$$
\liminf(f_w(u)+f_{w'}(u))\ge1-u,\qquad
\liminf f_{w'}(u)\ge (s_w-u)_+ . \tag{6}
$$

The second is [the return lemma (7)](../gap-return/README.md). For the first, the pairs $n,m$ and $U,V$ were treated in that note. For the other four pairs put $\beta=1-\sqrt R$. Then $n/m=\beta+O(1/M)$ and $A_h/m=Z(\beta^2+O(1/M))$. Each of $U/n,V/n$ is within relative error $\exp(-x+O(H))$ of $Z\beta/G$, and $U/m,V/m$ have the same accuracy with target $Z\beta^2/G$. The targets are irrational since $Y_iY_j$ is nonsquare, and have logarithmic height $O(H)$ by $ZR\in\mathbb Z$, $G\le Z$. The relative errors are nonzero and the quotients by the targets are positive and unequal to 1. The support and height conditions follow from [the preceding estimates](../gap-height/README.md) for all four entries. The real threshold lemma there, applied to each ratio, now gives the first inequality since an absolute valuation difference above a threshold requires at least one exponent above it.

For the first triple in (3) the retained group at $k$ is $w=m$, and for the second it is $w=n$. By (4) and [Pastén, Theorem 2.5](https://arxiv.org/pdf/2312.03566#page=4), we obtain

$$
2\ell+q_\sigma-\tau
\ge P+\frac38\lim_{\delta\downarrow0}\liminf\int_\delta^1 (f_U+f_V+f_w)\,du. \tag{7}
$$

Here is the accounting. The odd part of the common gcd in each triple divides $2T c_i c_j(B\mp W)$, because $a_i a_j$ and $a_k b_k$ have disjoint odd supports. Ignore the single prime 2 at a cost $O(\log y/y)$ in each normalized count. An odd prime counted at a fixed threshold $u'>u>0$ for $U$ or $V$ reaches $a_i$ or $a_j$ with at least half the exponent minus $O(H)$ by $A_h=F_{h'}c_h a_h^2$. A prime counted for $w$ loses at most $O(H)$ on dividing by $g$. Removal of the odd part of the common gcd costs at most another $O(H)$. All these primes are distinct across the three groups by matching and coprimality. Thus for any fixed $0<\delta<1$, the normalized count of the divided product at $u$ dominates the three counts at $u+\delta$, up to the loss at 2, uniformly for $0<u<1-\delta$.

For the divided product, integrating its normalized count from 0 to 1 gives at most the sum of logs of its positive exponents divided by $H$. This is bounded by $(8/3+\epsilon)\log\rho_\sigma/H+O_\epsilon(1/H)$ for each fixed $\epsilon>0$. Apply (4) and the uniform comparison, take the height limit, then let $\epsilon$ and $\delta$ decrease to zero. This proves (7).

For $P$ we use the more precise form of [the cost calculation (9)](../gap-return/README.md). On $(s,1)$ the sum $f_{w_1}+f_{w_2}$ is charged to $P$. On $(t,s)$ the single count $f_{w_2}$ is charged. Indeed for any prime of $w_j$, $\log p\ge\log\nu_p(w_j)-s_M(w_j)y$. Integrate only above $s_{w_j}+\delta$, where each prime contributes at most $\log p/H$ to the normalized integral. Such primes divide $g$, and no prime is counted in both lists since $\log g=O(H)$. One can add these integrals to those in (7) **before** applying Fatou's lemma to their sum, using the common truncation and then $\delta\downarrow0$. This is valid since the finite-height sum of the two kinds of integrals is bounded by the left side in the limit, by the two separate upper estimates just proved.

## 4. Paying for the missing group

Fix $0<u<1$ and put $A=(1-u)/2$. For a lower bound at fixed $u$, take a further subsequence attaining the liminf of the weighted sum of counts being considered and then take limits in $[0,\infty]$ of all four counts. Denote the limits by the same symbols. They satisfy (6). The pointwise arguments also work for infinite values by the displayed lower bounds.

Put

$$
\Phi(z)=\frac9{32}\big(1+(2z-1)_+^2\big)+\frac{(1-z)^2}{2}.
$$

**If the retained slot is $w_2$**, each of the three retained counts is at least $s-u$ by (6), and their sum is at least $3A$ by the three pairwise real bounds. Its integral is therefore at least $\tfrac34(1+(2s-1)_+^2)$. Charging only the interval $(s,1)$ for $P$ adds at least $(1-s)^2/2$. Consequently $2\ell+q_\sigma-\tau\ge\Phi(s)$.

**If the retained slot is $w_1$**, write $J=f_U+f_V+f_{w_1}$. The pairwise bounds and transfers imply

$$
J\ge\max(3A,2A+s-u,2(s-u)+t-u)
=3A+\tfrac12(2s-1-u)_++(s+t-1-u)_+=:J_0 .
$$

Indeed $U,V$ both receive the transfer from $w_1$, and $w_1$ receives it from $w_2$. On $(t,s)$ we can count $A$ for the omitted slot while retaining $J_0$ in (7). To see this, if $f_{w_2}=A-z$ with $z>0$, then $s-u\le f_{w_2}<A$ so $J_0=3A$, and all three other counts are at least $A+z$. Thus

$$
f_{w_2}+\tfrac38 J\ge A+\tfrac38 J_0
$$

because $3\cdot3/8\ge1$. This applies to the combined integrals in §3. The contribution from $(s,1)$ to the cost of $g$ is at least $\int_s^1 2A\,du$, and the extra integral of $A$ on $(t,s)$ yields

$$
2\ell+q_\sigma-\tau\ge
\frac9{32}+\frac3{32}(2s-1)_+^2+\frac3{16}(s+t-1)_+^2+
\frac{(1-s)^2+(1-t)^2}{4}
\ge\Phi((2s+t)/3).
$$

The last step uses convexity with weights $1/3,2/3$ for the two positive-part squares, and $(s+t)/2\le(2s+t)/3$ for the last two squares.

In either case we have a bound by $\Phi(z)$ with $z=s$ or $(2s+t)/3$. This convex function has derivative zero at $17/26$ and value $153/416$ there. This proves (1).

## 5. Near the previous coefficient

The [earlier calculation in §4](../gap-return/README.md) gives, using $\operatorname{rad}(Z)\le Z$,

$$
3\ell-2\tau\ge\frac3{16}\big(1+(2s-1)_+^2\big)+(1-s)^2+(s-t)^2. \tag{8}
$$

For $\ell\le11/112+1/100000$ we must have $s>1/2$. Put $e=\ell-11/112$. Completing the square in (8) gives

$$
\tfrac74(s-11/14)^2+(s-t)^2\le3e,\qquad e\ge0.
$$

At $e=0$ we have $s=t=11/14$ and $\Phi(11/14)=621/1568$. Subtracting $2\ell$ gives the first constant of (2) and (5) costs at most another $2\ell$, giving the second.

For the stated neighborhood, $\Phi'(11/14)=3/7$. Its tangent there, (5) and Cauchy–Schwarz give

$$
\liminf\frac{\log Q_\sigma^*}{H}\ge
\frac5{1568}-4e-\sqrt{\left(\frac9{49}\frac47+\frac1{49}\right)3e}.
$$

Indeed $|z-11/14|\le |s-11/14|+(s-t)/3$. At $e=1/100000$ the right side is strictly greater than $1/1000$. This proves Theorem B by subsequences.

## 6. Scope and checks

The proof shows precisely what the fourth term can cost when grouped in either direction. A uniform improvement of $11/112$ from (1) alone would need an upper bound on at least one of the two residual radicals. Large values of both are still possible under the inequalities proved here.

Run `python3 check.py` here using Python 3 and SymPy. The [checker](check.py) and [output](check.log) cover symbolic identities, rational constants, pointwise inequalities on a finite grid and integer tests for both notes. They do not certify the analytic theorems.
