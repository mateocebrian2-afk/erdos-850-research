# Integer discrepancies in the separate groups

## 1. Scope

Use [the main note](README.md) and [the general power notation](POWERS.md). Thus $Y_l/X_l=(b/a)^q$ for some fixed $q\ge2$ in lowest terms, $C_e=|b^{\phi_e}\Phi_e(a/b)|$ for $e\mid q$, and the primes of each applicable $g_h$ are assigned to a divisor $e$. In this note a cell $(h,e)$ means that set of primes. For a union $D$ of cells let
$$
J_D(S)=\prod_{\substack{p\in D\\ w-2r\in S}}p^w,\qquad
r=\nu_p(X_h),\qquad w=\nu_p(Y_h).
$$
For $l=i$ or $j$ include the whole shift $l$ as a further single cell. The two rows $i,j$ have disjoint prime supports. Omitting the subscript $D$ takes the whole pair.

Here we additionally assume a hypothetical sequence satisfying
$$
x=\log M\to\infty,\quad y=\log x,\quad H=y^2/\log y,\qquad
\frac{\log Z}{H}\to\frac{11}{112}.
$$
This is the limiting coefficient in the earlier published-input argument. We do not assume the proposed $5/3$ estimate. The following conclusions depend on the analytic reductions in §2. Neither the finite obstruction nor the equal division of factors in the other two notes depends on these reductions.

**The three discrepancies.** Say a cell is large at exponent $\xi$ if $\log J_D(\{-1,0,1\})>x^\xi$ in that cell. For every fixed $0<\xi<1$, eventually the following hold.

* If $l=i$ or $j$, **all** $\tau(q)+1$ cells are large.
* If $l=k$, each column $e$ has a large cell, and at least one column has **both** cells large. Thus at least $\tau(q)+1$ cells are large. For a square this means at least three of the four sign groups, even if the exceptional group varies.

**Two discrepancies.** Set $t=\tau(q)+1$ if $l=i$ or $j$, and $t=\tau(q)$ if $l=k$. Then
$$
\boxed{\log J(\{0,1\})\ge
x^{11/14+\sqrt{(9t-23)_+/(196t)}-o(1)}}\qquad(t\ge3). \tag{1}
$$
In particular, for a square ratio inside the consecutive pair the exponent is $11/14+1/\sqrt{147}=0.86819\ldots$. The same exponent holds for any fixed composite power at the omitted shift. If $\log J(\{0\})\le x^{11/14+o(1)}$, necessarily $t\le11$. These conclusions allow the exact doubling and excess-one lists to coexist.

## 2. Earlier inputs

Put $n=X_k$, $m=Y_k$, $g=g_k$, $A_h=ZX_h^2/Y_h$ for $h=i,j$, $c_*=c_i c_j$ and
$$
s=11/14,\quad A=1-s=3/14,\quad P=9/392,\quad C=41/784,\quad
f_W(u)=\frac{\log y}{y}\#\{p:\nu_p(W)>x^u\}.
$$
We use [PR 108, TAILS §2](https://github.com/mateocebrian2-afk/erdos-850-research/blob/fa95217009dd5d799b38ce21c12af7d1f4a1c7ef/gap-balance/TAILS.md), at $b=3/8$ in that note, with [PR 104, §§2–5](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md). Their analytic sources are [Pastén, Theorems 2.1 and 2.5](https://arxiv.org/pdf/2312.03566#page=3). The needed implications at the given limit are
$$
\begin{gathered}
\log c_*/H\to C,\qquad \log(Zc_*/\operatorname{rad}(Zc_*))=o(H),\\
f_n(u),f_m(u),f_{A_i}(u),f_{A_j}(u)\to(1-u)/2\quad(s<u<1),\\
\nu_p(W)\le p x^{s+o(1)}\quad
(W=n,m,A_i,A_j,Y_i,Y_j)
\end{gathered} \tag{2}
$$
uniformly in $p$ in the last line. We have $\log\operatorname{rad}(a)=O(H)$ and $\limsup f_a(u)\le(1-u)/2$ for $s<u<1$. For $l=k$ use $a^q\mid n$ and $\operatorname{rad}(n)\mid g$. For $l=i$ or $j$ use $A_l=F_hc_l a^{2q}$ for the other member $h$ and $\operatorname{rad}(a)\mid c_l$.

## 3. Rational approximations that select groups

Use the following disjoint groups $D$.

* For $l=k$ take one whole column at a time.
* For $l=i$ or $j$ take one cell at a time.

For a group indexed by $e$ use $Q_D=C_e/a^{\phi_e}$. For the extra whole shift $l$ use $Q_D=b/a$. In addition, for $l=k$ we may select **one cell in each column**, with any orientation, and use their union as $D$. Let $S'$ consist of the columns selecting row $j$, and $v=\sum_{e\in S'}\phi_e$. Then use
$$
Q_D=\frac{a^{q-2v}\big(\prod_{e\in S'} C_e\big)^2}{g_i^2} . \tag{3}
$$
In each case $Q_D$ is, up to a rational multiplier of logarithmic height $O_q(H)$, a bounded power of $a$ times a product of the assigned parts of $g_h$ in $D$ to bounded signed powers. In the extra cell one may instead use $b$, which divides $Y_l$. Indeed (3) cancels the entire part of $g_i$ in columns $S'$ and retains that of $g_j$ there, retaining the inverse part at $i$ elsewhere. To check the cost, $C_e$ divided by the product of its gcds with the applicable $g_h$ divides $d$ by [the power argument, §§1,5](POWERS.md). Replacing those gcds by assigned parts costs $O_q(1)$ in height.

Each $Q_D$ approximates a positive algebraic number $\alpha$ of degree bounded in terms of $q$ and logarithmic height $O_q(H)$ with
$$
0<|1-Q_D/\alpha|\le\exp(-x+O_q(H)). \tag{4}
$$
Indeed $R=\Delta^2/(Y_iY_j)$ has denominator dividing $Z$ and $0<R<1$. Let $z=a/b$ and $z_0=(1-\sqrt R)^{1/q}$. Since $\Delta/Y_l=\sqrt R(1+O(1/M))$, we have $z=z_0+O_q(\exp(-x+O_q(H)))$. Both $z_0$ and $1-z_0$ are bounded below by $\exp(-O_q(H))$ using $1/Z\le R\le1-1/Z$. Replace $z$ by $z_0$ in $|\Phi_e(z)|/z^{\phi_e}$ or $1/z$ to obtain the target. For (3) use the exact expression
$$
Q_D=\frac{F_i}{c_i g}\frac{m}{m+t_i}
 z^{q-2v}\prod_{e\in S'}\Phi_e(z)^2,
$$
and also replace $m/(m+t_i)$ by 1. These substitutions give the upper bound in (4), since $\Phi_e$ for $e>1$ has no zero on $[0,1]$.

Equality to the target is impossible by height. The reduced denominator in $C_e/a^{\phi_e}$ is $a^{\phi_e}$ and $\log a\gg_q x$ by the entry sizes. For (3) every selected cell supplies log size $\gg_q x$ by (1) of the power argument, with no cancellation between the selected parts of different cells. Also $a$ is coprime to every $C_e$ and $\gcd(a,g_i)\le2$ since $a\mid X_k$ in this case. Even the bounded powers of 2 shared here affect the height by only $O_q(1)$ before the multiplier of height $O_q(H)$. Thus $h(Q_D)\gg_q x$ in all cases.

## 4. Counting and paying for high powers

For $S$ containing zero suppose $\log J_D(S)\le x^{\xi+o(1)}$ for some $s\le\xi<1$. Let $f_D^{\rm out}(u)$ count primes in $D$ with $w-2r\notin S$ and $w>x^u$, normalized by $\log y/y$. Then
$$
\liminf f_D^{\rm out}(u)\ge(1-u)/2\qquad(\xi<u<1). \tag{5}
$$
To see this, apply Pastén's Theorem 2.1(i) to (4). Keep as separate generators the primes counted in $f_D^{\rm out}(u)$ or $f_a(u)$. Their log sum is $O_q(H)$ since each non-doubled prime in the pair divides $Z c_*$ and $\operatorname{rad}(a)$ has the same log bound. Combine everything else, including the inverse target, the rational multiplier and the discarded powers, into one generator of height $O_q(H x^u)$, omitting torsion. This is possible because each retained cell draws powers at most a fixed multiple of $w$ in absolute value. If there are $r_0$ distinct separate primes, taking logs of the approximation bound and using arithmetic-geometric mean gives
$$
(1-u-o(1))y\le r_0\log(K_q H/r_0)+O_q(\log y).
$$
Here $h(Q_D/\alpha)=O_q(x)$ and the term for $r_0=0$ is zero. For $r_0\le c y/\log y$ with fixed $c<1-u$ the right side is at most $(c+o(1))y$, by monotonicity on this range. Subtract the upper count for $a$ to obtain (5).

For $u>s$, a high prime has $\log p\ge (u-s-o(1))y$ by (2). Also $w>x^u$ implies $w>r$, since otherwise $p^w\mid c_h$. Thus if $|w-2r|\ge2$ the prime occurs at least twice in $Zc_*$. Such primes contribute $o(1)$ to the count by (2). This contradicts (5) for $S=\{-1,0,1\}$ if any tested group has log product at most $x^\xi$ along a subsequence for any fixed $\xi<1$. In the omitted case every column therefore has a large cell, using a slightly larger exponent first. If every column had a small cell one could select them all in (3), again impossible. This proves the first assertion.

Now take the $t$ disjoint groups in §3, without the additional selections. Put $\xi_D=s+\mu_D$ equal to the subsequential limit of $\log\max(1,\log J_D(S))/y$ clipped below at $s$. Thus $0\le\mu_D\le A$. By monotonicity, (5) gives the lower count $(1-\max(u,\xi_D))/2$ throughout $s<u<1$, trivially also if $\xi_D=1$. The integrated cost of this list is at least
$$
\int_s^1\frac{1-\max(u,\xi_D)}2\,du=\frac{A^2-\mu_D^2}{4}.
$$
In detail, integrate from $s+\epsilon$ first. By (2) each counted prime contributes at most $\log p/H$ to the integral eventually. Use Fatou and then let $\epsilon\downarrow0$.

For $S=\{0,1\}$ the contributing primes divide $c_*$ or have exponent at least two in $Z$. The latter cost $o(1)$ in total. For $S=\{0\}$ the primes divide $Zc_*$. In either case the two lists from $A_i,A_j$ above $s+\epsilon$ already use at least $P$ of the log budget after passage to the limit, by integrating their limits in (2). They are disjoint from each other and from all the high upper lists. Indeed $A_h=F_{h'}c_h(X_h/g_h)^2$, so a high prime there divides $X_h/g_h$ and hence $c_h$, and has $w=\nu_p(c_h)=O(H)$.

It follows that
$$
\sum_D \frac{A^2-\mu_D^2}{4}\le
\begin{cases}
C-P=23/784 & S=\{0,1\},\\
11/112+C-P=100/784 & S=\{0\}.
\end{cases}
$$
In the first case $\sum_D\mu_D^2\ge(9t-23)/196$, proving (1) by taking the maximum. For $t=3$ if two disjoint groups have $\mu_D=0$, the third has $\mu_D\ge1/7$. In the second case, if every $\mu_D=0$, then $9t\le100$. This proves the claimed restriction on $t$.
