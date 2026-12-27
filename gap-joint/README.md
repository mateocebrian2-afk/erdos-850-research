# Erdős #850 | Neighboring multiplicities and both Pell indices

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and ran the checks. Independent mathematical review is pending.

## 1. Scope and principal results

Let $M>N\ge3$ be integers with $\operatorname{rad}(X_h)=\operatorname{rad}(Y_h)$ for $X_h=N+h$, $Y_h=M+h$, $h=-1,0,1$. Take consecutive shifts $i<j$ and let $k$ be the remaining shift. Write
$$
\begin{gathered}
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y,\qquad
F_h=Y_h/\gcd(Y_h,X_h^2),\qquad Z=F_iF_j,\\
J(S)=\prod_{h=i,j}\prod_{\substack{p\mid Y_h\\ w-2v\in S}}p^w,\qquad
v=\nu_p(X_h),\qquad w=\nu_p(Y_h).
\end{gathered}
$$
Thus $J$ uses full upper prime powers. For $E=X,Y$, define the Pell index $r_E$ by
$$
\theta_E=(\sqrt{E_i}+\sqrt{E_j})^2=\varepsilon_E^{r_E},
$$
where $\varepsilon_E>1$ is the least totally positive unit greater than one at this embedding in the full integer ring of $\mathbb Q(\sqrt{E_iE_j})$. Consecutivity makes $\theta_E$ a totally positive quadratic unit. Let $\Omega$ count prime factors **with multiplicity**, and $\tau$ count positive divisors.

We study necessary conditions along hypothetical sequences of matches as $M\to\infty$. Retain the analytic inputs in [PR 108](../gap-balance/README.md). Take $b=3/8$ using [Pastén's earlier product theorem](https://arxiv.org/pdf/2312.03566#page=4), or $b=3/5$ additionally using the [proposed $5/3$ step](../gap-product/CM.md) following Zhang's preprint. The stronger row depends on that step. Set
$$
\ell=\frac{b(1+b)}{3(1+2b)},\quad s=\frac{1+b}{1+2b},\quad
A=1-s,\quad P=A^2/2,\quad C=\ell-2P,\quad \delta=C+\ell.
$$
Unless specified otherwise, assume **the limiting coefficient** $\log Z/H\to\ell$.

[Integrating below the cutoff](THRESHOLD.md) improves the exponent for the two classes $w=2v,2v+1$ at $\ell=8/55$ from $0.73967598\ldots$ to
$$
\log J(\{0,1\})\ge x^{\xi_*-o(1)},\qquad
\xi_*=\frac8{11}+\frac2{\sqrt{605}}=0.80858429\ldots .
$$
The note gives stronger coefficients away from the limit, including bounds for symmetric discrepancies. The correction counts a prime also at all the lower thresholds it passes.

[Separating the orders](DIVISORS.md) shows that each divisor $d>1$ of $r_Y$ forces, on **each** side, a separate product of exactly doubled upper powers with log $x^{1-o(1)}$. If the log of the exactly doubled powers at even one shift is $\le x^{1-\eta}$ for fixed $\eta>0$, then eventually $r_Y=1$.

Sections 2–5 below concern $r_X$. It is eventually odd, with $r_X\le x^{A+o(1)}$. Under the additional assumption $\log J(\{0\})\le x^{s+o(1)}$, the following bounds hold eventually. The final column is for any $a\mid r_X$ with $\log a=o(y)$.

| $b$ | $\ell$ | $s$ | $\delta/P$ | $\Omega(r_X)$ at most | $\tau(a)$ at most |
|---|---:|---:|---:|---:|---:|
| $3/8$ | $11/112$ | $11/14$ | $59/9$ | 10 | 5 |
| $3/5$ | $8/55$ | $8/11$ | $262/45$ | 9 | 4 |

**At the new endpoint.** Assume $\ell=8/55$ with the stronger input and $\log J(\{0,1\})\le x^{\xi_*+o(1)}$. Without any further bound on exact doubling, §§5–6 give
$$
\boxed{r_Y=1,\quad \Omega(r_X)\le5,\quad q^5\nmid r_X,\quad
q\ge x^{(1-\xi_*)/8-o(1)}\ \text{for every prime }q\mid r_X.} \tag{1}
$$
In the other direction, if $r_X$ has a nontrivial divisor $a$ with $\log a=o(y)$, the exponent for $\log J(\{0,1\})$ at $8/55$ rises to at least $8/11+7/\sqrt{1210}=0.92850857\ldots$ along that subsequence.

All bounds on the indices permit $r_X=r_Y=1$. No existence at either limit, strict improvement of the general coefficient, or resolution of #850 is asserted.

## 2. Information from the omitted shift

Put $n=X_k$, $m=Y_k$, $g_h=\gcd(X_h,Y_h)$, $c_h=g_h/\gcd(g_h,Y_h/g_h)$, $A_h=ZX_h^2/Y_h$ for $h=i,j$. The latter are integers. Write
$$
f_L(u)=\frac{\log y}{y}\#\{p:\nu_p(L)>x^u\}.
$$
By [PR 108, TAILS §2](../gap-balance/TAILS.md) and [THIRD §§2–3](../gap-balance/THIRD.md),
$$
\begin{gathered}
\log n=x+O(H),\quad \log\operatorname{rad}(n)=O(H),\quad
\log(c_ic_j)/H\to C,\quad \log(Zc_ic_j)/H\to\delta,\\
f_n(u), f_m(u), f_{A_i}(u), f_{A_j}(u)\longrightarrow (1-u)/2\qquad(s<u<1),\\
\nu_p(L)\le p x^{s+o(1)}
\quad(L=n,m,A_i,A_j,Y_i,Y_j,X_i,X_j).
\end{gathered} \tag{2}
$$
For the last two entries use $2\nu_p(X_h)=\nu_p(A_h)+\nu_p(Y_h)-\nu_p(Z)$. Every prime with $w\ne2v$ divides $Zc_ic_j$. Those of exponent at least two in this last integer have total log $o(H)$. The log radicals of $A_i,A_j$ are $O(H)$ by their factorizations in PR 108.

First, $4n=\theta_X+\theta_X^{-1}+6k$, with $\log\theta_X=x+O(H)$. If $r_X$ were even, we would have $4n=t^2-2+6k$ for the integral trace $t$ of $\varepsilon_X^{r_X/2}$. The [fixed-degree trace argument, §2](../gap-trace/THRESHOLD.md) for degree two gives $\liminf f_n(u)\ge1-u$, contradicting (2). Indeed $\log t=x/2+O(H)$ suffices there, since $\log\log t=y+O(1)$ and the two polynomials $t^2-8,t^2+4$ are irreducible. The estimate uses the fixed field of a root and $\log\operatorname{rad}(n)=O(H)$.

Next, the prime distribution in THIRD (6) gives, for every fixed $\eta>0$, a prime $5\le p\le x^\eta$ with $\nu_p(n)>x^s$ eventually. The limiting log weight of the prime set is positive on every nonempty open subinterval of $(0,\min(A,\eta))$. One of the roots $\beta=-k(3\pm\sqrt8)$ then has
$$
x^s/2\le\nu_p(\varepsilon_X^{r_X}-\beta)
\ll p(1+\log\varepsilon_X)(1+y)^{O(1)} . \tag{3}
$$
The first inequality follows by factoring $4n\theta_X$. For the second, apply [the local proof in PR 103, §4](../gap-four/PELL.md) to this quadratic unit and these roots. In detail the residue order of $\varepsilon_X$ divides $p-1$ or $p+1$ and sends $\beta$ to one as well. In the independent case [Bugeaud–Laurent, Théorème 3](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4) uses this common order, degree at most four, exponents $r_X,1$ and height parameters $1+\log\varepsilon_X+\log p,1+h(\beta)+\log p$. Here $h$ is absolute logarithmic height, $\log r_X=O(y)$ and $h(\beta)=O(1)$. In the dependent case the field must be $\mathbb Q(\sqrt2)$ since no nonzero power of $\beta$ is rational. Then $\varepsilon_X=3+\sqrt8$ and squaring to remove the sign reduces the bound to lifting $\varepsilon_X^{2(r_X\pm1)}-1$ from the residue order. The initial valuation is $O(p)$ by taking norms, the increment $O(y)$, and $r_X\to\infty$ in that field.

As $\log\varepsilon_X=(x+O(H))/r_X$, letting $\eta\downarrow0$ proves $r_X\le x^{A+o(1)}$.

## 3. Opposite signs at a single order

Select any fixed number of prime factors of $r_X$ with repetitions. Write their product as $\prod_{\nu=1}^z q_\nu^{m_\nu}$ with distinct primes. Extract a subsequence so that the pattern is fixed and
$$
a_\nu=\lim\frac{\log q_\nu}{Ay},\quad a_\nu\ge0,\quad\sum_\nu m_\nu a_\nu\le1 .
$$
Choose $d=\prod q_\nu^{j_\nu}$ with $0\le j_\nu\le m_\nu$. For each $e=\prod q_\nu^{f_\nu}\mid d$ define
$$
T_e=1-\sum_\nu (j_\nu-(f_\nu-1)_+)a_\nu,\qquad
L_e=\sum_{f_\nu>0}(f_\nu+m_\nu-j_\nu)a_\nu. \tag{4}
$$
Here $z_+=\max(z,0)$. Both parameters lie in $[0,1]$. Put $\zeta=\varepsilon_X^{r_X/d}$, $\sigma_i=1,\sigma_j=-1$. By [DIVISORS §2](DIVISORS.md),
$$
4X_h=\prod_{e\mid d} C_{h,e},\qquad
C_{h,e}=\zeta^{-\varphi(e)}\Phi_e(\sigma_h\zeta)^2
$$
with positive integer factors. At a prime $p\ge5$ of exponent greater than 2 in $C_{h,e}$, the residue order of $\sigma_h\zeta$ is exactly $e$. Its lists are disjoint over $e$ and the two shifts. The element $\sigma_h\varepsilon_X$ raised to the odd power $r_X/d$ is $\sigma_h\zeta$ of order $e$. Thus the original order of $\sigma_h\varepsilon_X$ is divisible by $\prod_{f_\nu>0}q_\nu^{f_\nu+m_\nu-j_\nu}$ and divides $p-1$ or $p+1$. Consequently
$$
\log p/y\ge A L_e-o(1). \tag{5}
$$

The ratio $C_{i,e}/C_{j,e}$ is different from one with
$$
-\log|1-C_{i,e}/C_{j,e}|\ge x^{s+A T_e+o(1)}. \tag{6}
$$
Indeed, for $l=\operatorname{rad}(e)$ and $c=e/l$, $\Phi_e(t)=\Phi_l(t^c)$ and $c$ is odd. The coefficient below the leading one of $\Phi_l$ is $-\mu(l)=\pm1$ by the cyclotomic product formula, also for $l=1$. At $t=\pm\zeta^c$ its monic normalization is $1-\mu(l)/t+O(l^2/|t|^2)$ by expanding the product over roots of unity. The squared ratio has a nonzero leading difference of magnitude $4/\zeta^c$. Here $l\le d\le x^{A+o(1)}$ and $c\log\zeta=(c/d)(x+O(H))=x^{s+A T_e+o(1)}$.

Suppose $\log J(\{0\})\le x^{s+A\rho+o(1)}$ for $0\le\rho<1$. In each factor remove the primes with exact doubling. Their lower powers have total log at most $\tfrac12\log J(\{0\})+O(1)$ and the remaining log radical is $O(H)$ by (2). Let $N_e(\lambda)$ count primes $p\ge5$ outside the removed set with exponent $>x^{s+A\lambda}$ in either factor $C_{i,e},C_{j,e}$, normalized by $\log y/y$. Then
$$
\liminf N_e(\lambda)\ge A(T_e-\lambda)_+\qquad(\rho<\lambda<1). \tag{7}
$$
To justify this use [Pastén, Theorem 2.1(i)](https://arxiv.org/pdf/2312.03566#page=3) on (6) as in [PR 108, (10)](../gap-balance/README.md). Keep the $l'$ high primes as generators, with total log $O(H)$, treating 2 and 3 separately. Combine the low and removed powers into one rational generator of height $O(H x^{s+A\lambda})$. The full height is $O(x)$. Taking logs and using arithmetic-geometric mean gives
$$
(A(T_e-\lambda)-o(1))y\le l'\log(K H/l')+O(\log y)
$$
for fixed $K$, interpreting the term as zero if $l'=0$. This gives (7).

## 4. A finite bound with arbitrary prime sizes

Take $\rho=0$. Each order costs at least $P\,F(T_e,L_e)$ in normalized prime logs, where
$$
F(T,L)=2LT+(T-L)_+^2 .
$$
Indeed fix $\eta>0$ small. Charge $A L_e y$ per prime counted at $\eta$, up to $o(y)$ by (5). In addition integrate the count in the original exponent variable $u=s+A\lambda$ from $s+A(L_e+2\eta)$ to 1, using zero for an empty interval. By (2) each contribution to this integral costs at most $(\log p-A L_e y)_+/H$ eventually. The total error in the first charge is $o(1)$ after division by $H$, since at fixed $\eta$ the normalized count is bounded by (2) and the available log radical. By (7), Fatou's lemma and $\eta\downarrow0$, the two bounds add to $A^2L_e T_e+A^2(T_e-L_e)_+^2/2$. Therefore for **every** $d$ chosen in §3,
$$
\boxed{\sum_{e\mid d} F(T_e,L_e)\le\delta/P.} \tag{8}
$$

One refinement is used for the pattern $q^v p$ with distinct primes. Take $d=q^v$ and $d'=q^v p$. Each list of order $q^j$ for $d$ can instead be charged using the two lists of orders $q^j,q^jp$ for $d'$. Indeed $\Phi_{q^j}(z^p)=\Phi_{q^j}(z)\Phi_{p q^j}(z)$, including $j=0$, so the coarse factor is exactly the product of those two finer factors after normalization. Raising the residue element for $d'$ to the power $p$ gives the one for $d$, so charges from different $j$ remain disjoint. We may sum the **larger** of the coarse cost and the sum of the two finer costs separately for each $j$. The letter $p$ here denotes the extra prime factor of the index.

[The exact interval proof](index_bound.py) excludes every pattern of 10 selected factors for $b=3/5$ and 11 for $b=3/8$. Here are details for independent reproduction.

1. For at least nine distinct primes take $d$ the product of the six with smallest $a_\nu$. Then $T_e\ge1/3$ and the sum is at least $64/9$.
2. Otherwise cover the closed simplex by splitting closed boxes $l_\nu/K\le a_\nu\le h_\nu/K$ with integer endpoints and $K=16384$. Intersect with $\sum m_\nu a_\nu\le1$ by rounding each resulting coordinate upper bound **upwards**.
3. For each choice of $j_\nu$, a lower bound for $K(1-\sum j_\nu a_\nu)$ is the larger of $K-\sum j_\nu h_\nu$ and $\sum(m_\nu-j_\nu)l_\nu$. Add $\sum(f_\nu-1)_+l_\nu$ for $KT_e$ and use the lower endpoints for $KL_e$. The function $F$ is nondecreasing in both nonnegative coordinates and homogeneous of degree two. Thus a strict excess over $K^2\delta/P$ excludes the whole box. For the two-prime refinement evaluate $T_e$ at upper endpoints (truncated below by zero) and $L_e$ at lower endpoints.
4. Subdivide only if necessary. The program raises an error at any unresolved box. [The transcript](index_bound.log) records all 42 and 56 patterns respectively.

This covers a possibly unbounded number of factors in $r_X$ by selecting just the indicated number on a subsequence.

## 5. Comparing each lower factor to the auxiliary integer at its shift

Let $d\mid r_X$ with $\log d/y\to\gamma$ and keep any fixed number $D$ of its distinct divisors $e$ (including 1 if desired). Use $C_{h,e}$ of §3. Put
$$
W=Z(M-N)^2/(Y_iY_j),\qquad \beta=1-\sqrt{W/Z}.
$$
As in PR 108, $0<W<Z$ are integers. Since $Y_iY_j$ is a product of consecutive positive integers it is not a square. Thus $\beta$ and its conjugate are positive and different, every positive power of $\beta$ is irrational, $h(\beta)=O(H)$ and $\beta\ge1/(2Z)$. With $a_e=\varphi(e)$ consider
$$
\Xi=\frac{C_{h,e}^d}{A_h^{a_e}}\left(\frac{Z\beta}{4}\right)^{a_e}.
$$
This number differs from 1 by irrationality. Since $X_h/Y_h=\beta+O(1/M)$, $4X_h=\theta_X+O(1)$ and $C_{h,e}=\zeta^{a_e}(1+O(a_e/\zeta))$, we have
$$
|1-\Xi|\ll d^2/\zeta+d\exp(O(H))/M,\qquad
-\log|1-\Xi|\ge x^{1-\gamma+o(1)} .
$$
Here $d\le x^{A+o(1)}$, so the expansions are uniform.

Suppose $\log J(S)\le x^{s+\mu+o(1)}$ for $S=\{0\}$ or $\{0,1\}$, $0\le\mu<A$. In each lower factor discard the primes from $J(S)$, whose total log contribution satisfies the same estimate up to $O(1)$. For $u>s+\mu$ keep the union of high primes (exponent $>x^u$) in the remaining part of $C_{h,e}$ and in $A_h$. The real estimate used in §3 applies in degree at most two, uniformly in the field. The low generator includes the algebraic coefficient, all low powers and the discarded part. Its height is $O(d H x^u)$, the full height $O(dx+dH)$ and the retained primes have total log $O(H)$. Thus the union has normalized lower count at least $(1-u-2\gamma)_+$. The two losses $\gamma$ come from precision and low height respectively.

By (2), after removing **all** the primes high in $A_h$, each factor still has normalized lower count at least $((1-u)/2-2\gamma)_+$. These primes have $w>x^u$ since $w=2v+\nu_p(Z)-\nu_p(A_h)$ and $v>x^u$. Their lists are disjoint over $e$ and the two signs apart from 2 and 3. Count all primes $p\ge5$ of $Y_h$ outside $J(S)$ with $w>x^u$ whose residue order for $\sigma_h\zeta$ belongs to the selected divisors. These larger lists inherit the lower bound, multiplied by $D$ at each shift, and are monotone in $u$.

For integration, first restrict to $w>x^{s+\eta}$ for fixed small $\eta>0$ and to $\nu_p(A_h)>x^{s+\eta}$ in the separate auxiliary lists. These are disjoint even across thresholds, since high primes of $A_h$ divide $c_h$ with $w=O(H)$, and the two $X_h$ are coprime. The auxiliary lists require at least $P$ of the log sum divided by $H$ in the limit $\eta\downarrow0$, by (2). For $S=\{0\}$ all the other lists use $Zc_ic_j$. For $S=\{0,1\}$ they use $c_ic_j$ except for primes of exponent at least two in $Z$, of total log $o(H)$. These exceptional primes have negligible normalized count at each $u>s$ by (2). Integrating the lower counts at $u>s+\mu$ and keeping their value just above $s+\mu$ for the interval below, as in [THRESHOLD §2](THRESHOLD.md), gives
$$
\boxed{\frac D2\left((A-4\gamma)_+^2-\mu^2\right)_+\le
\begin{cases}
\delta-P & S=\{0\},\\
C-P & S=\{0,1\}.
\end{cases}} \tag{9}
$$
Taking $\gamma=\mu=0$ in the first case proves the last column of §1, strengthening [DIVISORS (8)](DIVISORS.md). In the second case at $b=3/5$, taking $D=2,\gamma=0$ forces $\mu^2\ge A^2-(C-P)=49/1210$. This proves the claimed $0.92850857\ldots$ bound by subsequences.

Finally assume the new endpoint of §1. For $u>\xi_*$, the high primes in $Y_h$ outside $J(\{0,1\})$ are, up to negligible counts, those with $w=2v-1$. Their normalized count tends to $(1-u)/2$ at each shift by [THRESHOLD (9)](THRESHOLD.md). Hence $D((1-u)/2-2\gamma)_+\le(1-u)/2$. Choose $d=q$ a prime divisor of $r_X$ and $D=2$. Letting $u\downarrow\xi_*$ gives $\gamma\ge(1-\xi_*)/8$, as claimed.

## 6. Five factors at the endpoint, without an interval computation

Continue at the new endpoint and put $\rho=(\xi_*-s)/A=2/\sqrt{45}$, $h_0=1-\rho$. The upper index is one by [DIVISORS (1)](DIVISORS.md). We establish the upper bound on the number of lower factors directly.

For fixed $\lambda>\rho$ with $\lambda<1$, consider primes with $\nu_p(X_h)>x^{s+A\lambda}$ at either shift, with the normalization $\log y/y$ as before. By (2) each has either $\nu_p(A_h)>x^{s+A\lambda}$ or $w>x^{s+A\lambda}$. The second list excludes $J(\{0,1\})$ by size. Up to negligible normalized counts it has discrepancy $-1$. Therefore by [THRESHOLD (7), (9) and (10)](THRESHOLD.md) the combined count is at most $2A(1-\lambda)+o(1)$. With the further restriction $\log p/y\ge A L-o(1)$ the upper limit is at most
$$
2A\min(1-\lambda,1-L)\qquad(0\le L\le1).
$$
Indeed, for $L>\lambda$, divide the limiting log-weighted measures on $[AL,A]$ by the prime-size variable $t$ to recover counts. Each of the four lists supplies density $1/2$ there and the endpoints have no atoms.

Using (5) and (7) for any selected divisor $d$ and then letting $\lambda\downarrow\rho$ gives
$$
\sum_{\substack{e\mid d\\L_e\ge L}}(T_e-\rho)_+
\le 2\min(h_0,1-L). \tag{10}
$$
We record the short argument excluding six selected factors.

* For any two different primes with weights $a,b'$ use $d$ their product, $L=0$. All four terms have $T_e=1-a-b'$. Thus $a+b'\ge h_0/2$.
* For a prime of weight $a$ appearing at least twice, $d=q^2$ gives $3h_0-5a\le2h_0$, hence $a\ge h_0/5$. If it appears at least three times, $d=q^3$ gives $4h_0-9a\le2h_0$, hence $a\ge2h_0/9$. Dropping positive parts on the left preserves these necessary inequalities.
* Five occurrences of the same prime are impossible. Select five and take $d=q^2$. The terms $e=q,q^2$ both have $L_e\ge4a$ by (4). Thus $2h_0-3a\le2(1-4a)$, so $a\le2\rho/5<h_0/5$.

If among six factors no prime occurs more than three times, sort equal primes together and pair the first three with the last three in order. All pairs are distinct-prime pairs. Their weights sum to at least $3h_0/2>1$. If a prime occurs four times, pair it twice with the two others, leaving two occurrences of weight at least $2h_0/9$ each. The total is at least $13h_0/9>1$. Both contradict §3. This proves (1).

## 7. Reproduction and limits

Run from the repository root with Python 3.9 or later.

```sh
python3 gap-joint/check.py | diff -u gap-joint/check.log -
python3 gap-joint/index_bound.py | diff -u gap-joint/index_bound.log -
```

The first script checks constants, integral identities and examples of the cyclotomic factorization and lifting rules. The second certifies the finite exclusion in §4 by exact integer bounds on entire boxes. For a second, faster verification of the finite exclusion, run `python3 gap-one/verify.py | diff -u gap-one/verify.log -` from the repository root. See [the simplex argument](../gap-one/README.md#6-reproduction). The analytic estimates and their application require mathematical review. In particular these tests cannot decide whether a match exists.
