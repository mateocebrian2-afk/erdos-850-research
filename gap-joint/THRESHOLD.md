# Integrating the large exponents below the cutoff

27 December 2026 · Proposed partial results on Erdős #850

## 1. Statement

Let $M>N\ge3$ be integers. Suppose $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors at $h=-1,0,1$. Take consecutive shifts $i<j$ and let $k$ be the remaining shift. Write
$$
\begin{gathered}
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y,\qquad
g_h=\gcd(X_h,Y_h),\qquad T=2(M-N)/(g_{-1}g_0g_1),\\
F_h=Y_h/\gcd(Y_h,X_h^2),\qquad Z=F_iF_j,\qquad
J(S)=\prod_{h=i,j}\prod_{\substack{p\mid Y_h\\ w-2r\in S}}p^w,
\qquad (r,w)=(\nu_p(X_h),\nu_p(Y_h)).
\end{gathered}
$$
All logs are natural. We retain the analytic inputs in [PR 108, §§2–3](https://github.com/mateocebrian2-afk/erdos-850-research/blob/fa95217009dd5d799b38ce21c12af7d1f4a1c7ef/gap-balance/README.md). In particular $b=3/8$ uses Pastén's product bound. The version $b=3/5$ additionally requires the proposed $5/3$ step in [PR 104](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md) following Zhang's preprint. The earlier limiting coefficient is $c_0=b(1+b)/(3(1+2b))$.

**The two classes at and just above doubling.** For $b=3/5$, at $\log Z/H\to 8/55$ we obtain
$$
\boxed{\log J(\{0,1\})\ge x^{\,8/11+2/\sqrt{605}-o(1)}.} \tag{1}
$$
The new exponent is $0.80858429\ldots$, up from $1-\sqrt{41/605}=0.73967598\ldots$ in PR 108. Away from this limit we have, for example,
$$
\boxed{\log J(\{0,1\})\le x^{4/5+o(1)}
\quad\Longrightarrow\quad
\log Z-\frac{602}{901}\log T
\ge \left(\frac{88462}{608175}-o(1)\right)H.} \tag{2}
$$
The coefficient exceeds $8/55$ by $2/6689925$. More generally a strict improvement is available at every fixed exponent smaller than $8/11+2/\sqrt{605}$.

**The symmetric range.** Fix an integer $d\ge1$. Suppose $\log J(\{-d,\ldots,d\})\le x^{\xi+o(1)}$ for fixed $0\le\xi\le1$. With $K=1+d/2$, the coefficient $b(K+b)/(3(K+2b))$ in $\log Z-\frac23\log T$ now holds throughout $\xi\le1-b/(K+2b)$. For clarity the table shows pairs of the form (largest covered $\xi$, coefficient).

| $b$ | $d=1$ | $d=2$ |
|---|---:|---:|
| $3/8$ | $(5/6,\ 5/48)$ | $(19/22,\ 19/176)$ |
| $3/5$ | $(7/9,\ 7/45)$ | $(13/16,\ 13/80)$ |

Each result above allows deletion from $J$ of any set of primes with $\sum\log(2\log p)=o(y)$. The positions are treated in a single match, without a restriction on the indices. Sections 5 and 6 give counts for the individual signs and rigidity at the new endpoint. No solution of the general existence problem is claimed.

## 2. A monotonicity correction

Write $n=X_k$, $m=Y_k$, $U=ZX_i^2/Y_i$, $V=ZX_j^2/Y_j$, $c_h=g_h/\gcd(g_h,Y_h/g_h)$ and $c_*=c_i c_j$. For these bounds it suffices to study $\log Z=O(H)$ since $T^2<4Z$. Pass to subsequential limits $\ell,\tau,P,C$ for the logs of $Z,T,g_k,c_*$ divided by $H$. Write $L_Z,L_c$ for the limits of $\log(l/\operatorname{rad}(l))/H$ for $l=Z,c_*$ respectively, with $\operatorname{rad}$ the product of distinct primes.

For $w$ in $n,m,U,V,Y_i,Y_j$ use
$$
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>x^u\},\qquad
s_w=\lim\max\left(0,\max_{p\mid w}\frac{\log(\nu_p(w)/p)}y\right)
$$
after further extraction. Put $s=\max(s_n,s_m)$, $v=\max(s,s_{Y_i},s_{Y_j})$, $t=\max(v,s_U,s_V)$. We use (7)–(10) of PR 108, in particular
$$
\begin{aligned}
2P&\ge(1-s)^2,\qquad \ell\ge2\tau+2P+C,\\
3\ell&\ge 2\tau+2P+L_c+L_Z+
\frac b2\big(1+(2v-1)_+^2\big).
\end{aligned} \tag{3}
$$
Here $z_+=\max(z,0)$. The last line also holds with $s+t-1$ replacing $2v-1$, by the mixed estimate used in §5 there.

Suppose $0\in S$ and $\log J(S)\le x^{\xi+o(1)}$ after deleting the exceptional primes of §1. Let $f(u)$ count primes outside the entire class $S$ in $Y_iY_j$ with exponent greater than $x^u$, normalized by $\log y/y$. Equation (10) of PR 108 gives $\liminf f(u)\ge1-u$ for $u>\xi$. Since $f$ is decreasing in the weak sense, comparison with every fixed threshold just above $\xi$ gives
$$
\liminf f(u)\ \ge\ 1-\max(u,\xi)\quad(0<u<1).
$$
For $a\ge\max(s_{Y_i},s_{Y_j})$, the integral of each such prime above $a+\eta$ costs at most $\log p/H$ for any fixed $\eta>0$ eventually. Indeed if its exponent is $e$, the contribution is bounded by $(\log e-(a+\eta)y)_+/H$. Applying Fatou and then letting $\eta\downarrow0$ gives the normalized cost lower bound
$$
\int_a^1[1-\max(u,\xi)]\,du
=\frac{(1-a)^2-(\xi-a)_+^2}{2}. \tag{4}
$$
If $\xi>a$, the part below the cutoff contributes $(\xi-a)(1-\xi)$. The high primes must still pay this part when the original lower estimate only starts above $\xi$.

## 3. Symmetric discrepancies

For $S=\{-d,\ldots,d\}$ a high prime outside $S$ has $w\ge r$ eventually, since $w<r$ would give $p^w\mid c_h$ with $w$ larger than any fixed power of $H$. Thus it has exponent $|w-2r|\ge d+1$ in $Zc_*$. It contributes at least $d\log p$ to the log radical losses. Applying (4) at $a=v$ and using (3) gives, with $a'=1-v$ and $z=1-\xi$,
$$
3\ell-2\tau\ge K(a')^2-\frac d2(a'-z)_+^2+
\frac b2\big(1+(1-2a')_+^2\big),\qquad K=1+d/2 .
$$
The function on the right is strictly convex, with derivative positive at $1/2$. Its minimum on $[0,1]$ is attained at
$$
a'=\begin{cases}
 b/(K+2b)&z\ge b/(K+2b),\\
 (b-dz/2)/(1+2b)&z<b/(K+2b).
\end{cases}
$$
The first case gives the coefficient in §1. The second case gives the bound for all larger $\xi$ by substitution.

## 4. Exact doubling and excess one

Take $S=\{0,1\}$. Every high prime outside $S$ either divides $c_h$ or occurs at least twice in $Z$. The high primes of $U,V$ always divide $c_*$ and are disjoint from the high primes in $Y_i,Y_j$. Indeed $ZX_h^2/Y_h=F_{h'} c_h (X_h/g_h)^2$, so a high prime here divides $X_h/g_h$ and has $\nu_p(Y_h)=\nu_p(c_h)=O(H)$ by matching. We integrate $f_U+f_V$ above $t$ using its lower bound $1-u$ and the outside count above $t$ using (4). The costs fit simultaneously inside $C+L_Z$. With $A=1-s$, $B=1-t$ and $z=1-\xi$ this gives
$$
C+L_Z\ \ge\ B^2-\tfrac12(B-z)_+^2 . \tag{5}
$$
Add $q$ copies of the bound for $\ell$ in (3) to the version of its last line using $s+t-1$, for $0\le q\le1$. The available $L_Z$ covers $qL_Z$. Thus
$$
(3+q)\ell-2(1+q)\tau
\ge (1+q)A^2+qB^2-\tfrac q2(B-z)_+^2+
\tfrac b2\big(1+(1-A-B)_+^2\big).
$$
Since $A\ge B$, putting $a=(A+B)/2$ gives the lower bound
$$
F_q(a)=(1+2q)a^2-\tfrac q2(a-z)_+^2+
\tfrac b2\big(1+(1-2a)_+^2\big).
$$
The positive quadratic terms decrease when both arguments are replaced by their average, and the negative term cannot increase. The minimum of $F_q$ is unique and occurs at
$$
a=\begin{cases}
 b/(1+2q+2b)&z\ge b/(1+2q+2b),\\
 (b-qz/2)/(1+3q/2+2b)&z<b/(1+2q+2b).
\end{cases} \tag{6}
$$
For $b=3/5$, $z=1/5$, $q=1/300$, this gives $a=257/945$ and (2) follows by substitution. For the general strict improvement, the right derivative of $\min F_q/(3+q)$ at $q=0$ is
$$
\frac13\left(2A_0^2-\tfrac12(A_0-z)_+^2-c_0\right),
\qquad A_0=b/(1+2b).
$$
This follows by (6) and vanishing of the derivative in $a$. For $b=3/5$, $A_0=3/11$ and $2A_0^2-c_0=2/605$, so it is positive for $\xi<8/11+2/\sqrt{605}$. This proves (1) by subsequences.


## 5. Counting the positive discrepancies at the limiting coefficient

For the rest take $b=3/5$ and $\ell=8/55$. By [PR 108, TAILS, §2](https://github.com/mateocebrian2-afk/erdos-850-research/blob/fa95217009dd5d799b38ce21c12af7d1f4a1c7ef/gap-balance/TAILS.md), we have
$$
\begin{gathered}
s=v=t=8/11,\quad A=1-s=3/11,\quad P=A^2/2,\quad C=\ell-2P,
\quad L_Z=L_c=0,\\
D=C-P=\frac{41}{1210},\qquad \mu_*=\sqrt{A^2-2D}=\frac2{\sqrt{605}},\\
f_n(s+\lambda),\, f_m(s+\lambda),\, f_U(s+\lambda),\, f_V(s+\lambda)
\longrightarrow (A-\lambda)/2\qquad(0<\lambda<A).
\end{gathered} \tag{7}
$$
In particular all primes occurring at least twice in $Zc_*$ have total log $o(H)$.

Suppose $\log J(\{0\})\le x^{s+\mu+o(1)}$ for some $0\le\mu\le A$. At a fixed $0\le\lambda<A$, count the primes at either position with $w=2r+1$ and $w>x^{s+\lambda}$. Let $K_+(\lambda)$ denote their number times $\log y/y$ and $L_+(\lambda)$ their log sum divided by $H$. Put $\rho=\max(\mu,\lambda)$. We obtain
$$
\boxed{\begin{aligned}
\liminf K_+(\lambda)&\ge\left(A-\sqrt{\rho^2+2D}\right)_+,\\
\liminf L_+(\lambda)&\ge\tfrac12(\mu_*^2-\rho^2)_+ .
\end{aligned}} \tag{8}
$$
Both estimates hold with the extra restriction $p>x^\lambda$. They give positive lower bounds throughout $\rho<\mu_*$. If instead the product of **distinct** doubled primes has log $O(H)$, (8) holds with $\mu=0$ for the union of the exact and excess-one lists.

To prove this, use the outside count of §2 with $S=\{0\}$, $\xi=s+\mu$. In the bounded log radical variant, simply count all high primes of $Y_iY_j$ by the same real estimate, since its log radical is $O(H)$. For every fixed $u=s+\alpha>s+\rho$ we have lower count $A-\alpha$. By monotonicity on the full interval $0<\alpha<A$, the list above the additional fixed cutoff $s+\rho$ has lower count $A-\max(\alpha,\rho)$. We may take the count at $\max(s+\alpha,s+\rho)$, using a right limit for the lower bound at equality.

Except for the positive list under study, these primes either belong to $c_*$ or have exponent at least two in $Z$. The latter have negligible log sum. The high primes of $U,V$ already require $P$ of the total normalized log $C$, by (7) and disjointness. Thus the remaining integrated counts cost at most $D$. This statement uses fixed lower integration endpoint $s+\eta$ first, followed by $\eta\downarrow0$, as in (4). Integration of the total count gives $(A^2-\rho^2)/2$, proving the log bound in (8).

For the count bound pass to a subsequence realizing the lower limit $K_*$ of $K_+(\lambda)$, assumed finite. The part outside this positive list has lower count $(A-\max(\alpha,\rho)-K_*)_+$. Its integral on $(0,A)$ is at most $D$. When $K_*<A-\rho$ the integral is $((A-K_*)^2-\rho^2)/2$. Otherwise the desired bound is immediate. This proves (8). Replacing $\lambda$ by $\lambda+\eta$ first forces $p>x^\lambda$ by $s_{Y_h}\le s$ and then $\eta\downarrow0$ gives the asserted restriction. For the case $\rho=A$ both bounds are zero.

## 6. Rigidity if the new endpoint is attained

Suppose now that
$$
\log J(\{0,1\})\le x^{s+\mu_*+o(1)} .
$$
Let $f_h^-(\lambda)$ count primes with $w=2r-1$ and $w>x^{s+\lambda}$ at $h=i$ or $j$ separately, normalized by $\log y/y$. Then for $0<\lambda<A$,
$$
\boxed{f_h^-(\lambda)\longrightarrow
\frac{A-\max(\lambda,\mu_*)}{2},\qquad
\frac{\log c_h}{H}\longrightarrow\frac C2.} \tag{9}
$$
To see this, for $\lambda>\mu_*$ apply the real estimate at $Y_h/m$ with the entire contribution from $\{0,1\}$ in the low generator. The log radical of all the remaining factors is $O(H)$, and (7) gives the count for $m$. The lower count for the remaining high primes at $Y_h$ is therefore $(A-\lambda)/2$. Terms of discrepancy outside $\{-1,0,1\}$ are negligible since the corresponding primes have total log $o(H)$ and each has $\log p\ge(\lambda-o(1))y$. Monotonicity extends this lower bound to the right side of (9) for all $0<\lambda<A$.

The lower bound integrates to $(A^2-\mu_*^2)/4$ at each position. The high list for $A_i'=U$ or $A_j'=V$ costs an additional $A^2/4$ at the same position. Their sum is $C/2$, and the two positions together use all of $C$. Thus (9) follows. In detail the lower bound for each integral on any compact subinterval of $(0,A)$ must be attained, by subtracting the other lower bounds using Fatou and then letting the endpoint cutoffs tend to zero. Monotonicity and continuity of the limiting functions now give the pointwise limits by averaging on adjacent intervals.

There is also a distribution by prime size. For each of the two kinds of lists below define $\theta$ as shown.
$$
\begin{array}{c|c|c}
\mathcal P&\text{exponent } e &\theta\\ \hline
p\mid Y_h,\quad w=2r-1,\quad w>x^s & w&\mu_*\\
p\mid A_h',\quad\nu_p(A_h')>x^s &\nu_p(A_h')&0
\end{array}
$$
For each bounded continuous function $\phi$ on $[0,\infty)$,
$$
\lim\frac1H\sum_{p\in\mathcal P}\log p\,\phi\!\left(\frac{\log p}{y}\right)
=\frac12\int_\theta^A t\phi(t)\,dt. \tag{10}
$$
This uses the saturation argument of [PR 108, THIRD, §3](https://github.com/mateocebrian2-afk/erdos-850-research/blob/fa95217009dd5d799b38ce21c12af7d1f4a1c7ef/gap-balance/THIRD.md). Indeed let $a_p=(\log e)/y-s$, $t_p=(\log p)/y$. For fixed $\eta>0$ the $a_p>\eta$, with weights $\log y/y$, converge as finite measures to half Lebesgue measure on $[\max(\theta,\eta),A]$ by (7), (9), and $a_p\le A+o(1)$. Also $a_p\le t_p+o(1)$ uniformly, and the total log weight for each list must tend to $(A^2-\theta^2)/4$ on the $H$ scale by the two disjoint lower bounds proving (9). Consequently the normalized sum of $|a_p-t_p|$ on $a_p>\eta$ has upper limit at most $\eta^2/4$, and the omitted log weight has the same upper bound. This proves the replacement of $a_p\phi(a_p)$ by $t_p\phi(t_p)$ for bounded Lipschitz functions, followed by $\eta\downarrow0$. For continuous bounded functions use uniform approximation on $[0,A+1]$ and the same absolute difference bound on the tail.

Finally, if also $\log J(\{0\})\le x^{s+o(1)}$, the real count at $Y_h/m$ after removing only the exact doubled powers, together with (9), gives **at each position separately**
$$
\liminf f_h^+(\lambda)\ge(\mu_*-\lambda)_+/2,
$$
where $f_h^+$ uses $w=2r+1$ and the same threshold as $f_h^-$. This holds at $\lambda=0$ as well by monotonicity. Hence at least $(1/\sqrt{605}-o(1))y/\log y$ such primes occur at each position above $x^s$ in exponent, and their log sum is at least $(1/605-o(1))H$ by integration. This last assertion needs both endpoint assumptions. In general (8) remains a joint bound and the three classes may coexist.

