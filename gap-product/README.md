# Erdős #850 | A stronger bound for every pair and a restriction on the Pell index

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed this application and ran the checks. Independent mathematical review is pending. The estimate with exponent $5/3$ for valuation products is due to earlier work, detailed below.

## 1. Results and dependencies

Let $M>N\ge3$ be integers and put $X_h=N+h$, $Y_h=M+h$. Suppose $X_h,Y_h$ have the same prime divisors at $h=-1,0,1$. For any pair $i<j$ let $k$ be the remaining shift and define

$$
\begin{gathered}
g_h=\gcd(X_h,Y_h),\qquad F_h=Y_h/\gcd(X_h^2,Y_h),\qquad Z=F_iF_j,\\
\Delta=M-N,\qquad T=2\Delta/(g_{-1}g_0g_1),\qquad D=\operatorname{sf}(Y_iY_j),\\
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y.
\end{gathered}
$$

Here $\operatorname{sf}(b)$ retains primes of odd exponent, whereas $\operatorname{rad}(b)$ retains every prime once. The logs are natural and the estimates concern sufficiently large $M$.

**Proposed bounds with the $5/3$ input.** For any pair, including consecutive ones,

$$
\boxed{\log Z\ge\tfrac23\log T+(8/55-o(1))H.} \tag{1}
$$

Two refinements are

$$
\begin{aligned}
\log Z+\tfrac14\log D&\ge\tfrac12\log T+(33/170-o(1))H,\\
\log(F_{-1}F_1)&\ge
\left(\tfrac{75\sqrt{21}}{112}-\tfrac{43}{16}\right)\log T+
\left(\tfrac{45-9\sqrt{21}}{16}-o(1)\right)H.
\end{aligned} \tag{2}
$$

The second coefficient in the endpoint bound is about $0.234801$. In particular, even if $\log D/H\to59/392$, the value forced at the previous limiting coefficient, the first inequality of (2) gives $\liminf\log Z/H\ge20857/133280>8/55$. At the **new** limit $8/55$, §4 instead forces $\log D/H\to131/605$.

These statements use the valuation-product estimate in [the CM appendix](CM.md). It adapts the complete-orbit method of [Ruiyi Zhang, §§2–5](https://ryzfsu.github.io/html/abc-valuation-product-5over3/) to the many-prime case needed here. [Akram Younso](https://hexagonmath.org/pdf/2612.00251v1) also states the $5/3$ exponent. Both are preprints. We supply the restricted proof for scrutiny and distinguish the following version which does not need that step.

**Results using only the earlier $8/3$ input for products.** For consecutive pairs the coefficient $11/112$ increases by at least $\gamma^2/6$ whenever the Pell index $r$ of §5 satisfies $r\ge(\log M)^\gamma$ for a fixed $\gamma>0$. For consecutive pairs, if either upper entry is a square, the coefficient is at least $13/128$. For the endpoints the improved coefficient is $(72-9\sqrt{39})/100$, about $0.157950$. These refinements follow from §§5–6 with [Pastén, Theorem 2.5](https://arxiv.org/pdf/2312.03566#page=4).

There is no claim of an explicit height cutoff, existence at either limiting value, or a solution of #850. The arguments avoid relying on a general abc bound of the form $c\ll_\epsilon\operatorname{rad}(abc)^{1+\epsilon}$.

## 2. Inputs from the earlier notes

We recall the precise ingredients of [the common-difference argument](../gap-height/README.md) and [the return argument](../gap-return/README.md). Write

$$
a_h=X_h/g_h,\quad b_h=Y_h/g_h,\quad c_h=g_h/\gcd(g_h,b_h),\quad
g=g_k,\quad n=X_k,\quad m=Y_k,\quad R=\Delta^2/(Y_iY_j).
$$

The integer $T$ is positive. We have $0<R<1$, $c_h Y_h=F_hg_h^2$, $\operatorname{rad}(a_h)\mid c_h$ and
$$
T^2g^2 c_i c_j=4ZR<4Z,\qquad D=\operatorname{sf}(Z c_i c_j).
$$

For $h=i,j$, with $h'$ the other member of the pair, form $A_h=ZX_h^2/Y_h=F_{h'}c_h a_h^2$. Put $G=\gcd(A_i,A_j)$, $U=A_i/G$, $V=A_j/G$. We have $1\le A_j-A_i=(j-i)Z(1-R)\le2Z$. The primitive triple $U+(V-U)=V$ has radical

$$
\rho\le 2Z\,\operatorname{rad}(Z)\operatorname{rad}(c_i c_j). \tag{3}
$$

For (1)–(2) it suffices to study that regime by subsequences, since $T^2<4Z$ and all coefficients of $\log T$ are below 2. Take limits $\ell,\tau,P,C,\delta$ of the logarithms of $Z,T,g,c_i c_j,D$ divided by $H$, respectively. Then $\ell\ge2\tau+2P+C$.

For $w\in\{n,m,U,V\}$ set

$$
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>\exp(uy)\},\qquad
s_w=\lim\max\left(0,\max_{p\mid w}\frac{\log(\nu_p(w)/p)}{y}\right).
$$

Pass to further subsequences as necessary. The $s_w$ lie in $[0,1]$. Order the slots $n,m$ as $w_1,w_2$ with $s=s_{w_1}\ge t=s_{w_2}$. For any two different slots $w,w'$ and $0<u<1$ we use

$$
\liminf(f_w(u)+f_{w'}(u))\ge1-u,\qquad
\liminf f_{w'}(u)\ge(s_w-u)_+ . \tag{4}
$$

The second assertion is [the return argument, (7)](../gap-return/README.md). For the mixed real pairs in the first assertion use $\beta=1-\sqrt R$ and the threshold lemma in [the common-difference argument, §3](../gap-height/README.md). We have $n/m=\beta+O(1/M)$ and $A_h/m=Z(\beta^2+O(1/M))$. Each of $U/n,V/n$ approximates $Z\beta/G$, and $U/m,V/m$ approximate $Z\beta^2/G$, with relative errors $\exp(-x+O(H))$ or smaller. All targets are irrational of height $O(H)$ because $Y_iY_j$ is nonsquare, $(j-i)ZR$ is integral and $G\le2Z$. The four entries have log size $x+O(H)$ and log radical $O(H)$. Thus the real lemma applies to each ratio, and a large valuation difference requires a large exponent in at least one entry.

For integrals of these counts we use lower limits with the lower endpoint first raised by a fixed positive amount, which is then sent to zero. A count for $n$ or $m$ integrated above its own $s_w$ costs at most $P$ **in total for both lists**, since $\log p\ge\log\nu_p(w)-(s_w+o(1))y$ and the high primes are disjoint and divide $g$. They are disjoint because $\log g=O(H)$. The analogous lists for $U,V$ cost at most $C$ in total, since they are coprime and a high prime must divide the corresponding $a_h$, hence $c_h$. In particular [the return argument, (9)](../gap-return/README.md) gives

$$
P\ge\tfrac12((1-s)^2+(s-t)^2). \tag{5}
$$

Throughout, combined lower bounds on integrals follow by adding the truncated counts **before** applying Fatou's lemma. At fixed $u$ one may take limits of all counts in $[0,\infty]$ along a further subsequence attaining the relevant liminf. The resulting limits obey (4).

## 3. Product estimates and the new coefficients

Use the parameter $b=3/5$ for the [restricted lemma](CM.md), or $b=3/8$ for Pastén's earlier product theorem. For either input we get

$$
\liminf\frac{\log\rho}{H}\ge
b\,\liminf\int_0^1(f_U+f_V)\,du\ge
\frac b2\big(1+(2s-1)_+^2\big). \tag{6}
$$

Indeed $U,V$ have disjoint support and (4) at $u=1/2$ forces the number of primes in the triple to tend to infinity. Its largest valuation is $O(x)$, hence the $4\log E$ in the restricted lemma is $O(y)=o(H)$. A prime of exponent $e$ contributes at most $\log(e)/H$ to the integral. The lower bound integrates $\max(1-u,2s-2u)$.

Put $c_*=c_i c_j$ and take a further limit

$$
L_c=\lim\frac{\log(c_*/\operatorname{rad}(c_*))}{H}.
$$

Combining (3), (5), (6) and $C\le\ell-2\tau-2P$ yields

$$
\begin{aligned}
3\ell-2\tau
&\ge L_c+2P+\tfrac b2(1+(2s-1)_+^2)\\
&\ge L_c+(s-t)^2+\frac{b(1+b)}{1+2b}.
\end{aligned} \tag{7}
$$

Indeed $(1-s)^2+\tfrac b2(1+(2s-1)_+^2)$ is strictly convex, with minimum at $s=(1+b)/(1+2b)$. This proves (1).

Also $\operatorname{rad}(Z c_*)\le\sqrt{Z c_* D}$ prime by prime. Keeping the radical of the product together in (3), which is valid by the factorization of $A_h$, we have $\rho\le 2Z\sqrt{Z c_* D}\le4Z^2\sqrt D/(Tg)$. Thus

$$
2\ell+\delta/2-\tau
\ge \tfrac12(1-s)^2+\tfrac b2(1+(2s-1)_+^2)
\ge \frac{b(1+2b)}{1+4b}.
$$

The minimum is at $(1+2b)/(1+4b)$. This gives the first part of (2) with $b=3/5$.

## 4. What equality would require

Suppose $\ell=b(1+b)/(3(1+2b))$. Then (7) forces $\tau=L_c=0$, $s=t=(1+b)/(1+2b)$ and $2P=(1-s)^2$. Also $\log\rho/H$ must tend to $3\ell-2P$. The second radical estimate of §3 now gives $3\ell-2P\le2\ell+\delta/2-P$. Conversely $D\le Zc_*$ gives $\delta\le 2\ell-2P$. Hence $\delta=2\ell-(1-s)^2$.

| Valuation exponent | Limiting $\ell$ | $s=t$ | $P$ | $\delta$ |
|---|---:|---:|---:|---:|
| $8/3$ | $11/112$ | $11/14$ | $9/392$ | $59/392$ |
| $5/3$ | $8/55$ | $8/11$ | $9/242$ | $131/605$ |

Both limiting cases would require a consecutive pair by §6. The first row describes saturation of the earlier argument considered on its own. The stronger estimate rules out that row.

## 5. Ramification and the index of the Pell unit

For this section take consecutive positions. Write $K=\mathbb Q(\sqrt D)$ and let $\varepsilon>1$ be the least totally positive unit greater than one at the given embedding of its full integer ring. Set

$$
\theta=Y_i+Y_j+2\sqrt{Y_iY_j}=\varepsilon^r,\qquad
\alpha=\lim\frac{\log\max(1,\log\varepsilon)}{y},\qquad
J=(1-\alpha)^2+(1-3\alpha)_+^2 .
$$

Indeed $\theta$ has integral trace and norm one. As $\log\theta=x+O(1)$, after passing to subsequences $0\le\alpha\le1$ and $\log r/y\to1-\alpha$.

**Ramification gives a loss even when $D$ is large.** We claim

$$
L_c\ge J/2,\qquad C\ge J,\qquad P\ge J/2. \tag{8}
$$

Here we use [the Pell estimates §§2–5, at the exact revision in PR 103](https://github.com/mateocebrian2-afk/erdos-850-research/blob/509d2297dec282fb3a45aa55ef0b006f003cc65b/gap-four/PELL.md). Specifically, each entry has $\liminf f_w(u)\ge(1-\alpha-u)_+$, and for $p\ge5$ of exponent $e>0$ in it, $\log e\le\log p+(\alpha+o(1))y$ uniformly. The new point is that for $p\mid D$, $p\ge5$, one has the stronger

$$
\log e\le(\alpha+o(1))y . \tag{9}
$$

To see this, such $p$ ramifies in $K$, so conjugation is trivial on its residue field. The residue order of $\varepsilon$ divides 2 by its norm. For $e>H^2$ the Laurent polynomial formulas of the cited note give $\nu_p(\varepsilon^r-\beta)\ge e/2-O(H)$ for a nonzero root $\beta$ of height $O(H)$ and degree at most four. The residue of $\beta$ agrees with that of $\varepsilon^r$. In [Bugeaud–Laurent, Théorème 3](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4), the common residue order is therefore at most two. In the independent case, the bound in §4 of the Pell note becomes $(1+\log\varepsilon)H^{O(1)}$, because $\log p\le\log D=O(H)$, so even the logarithmic height parameters and the squared maximum there cost only polynomial factors in $H$ apart from $1+\log\varepsilon$. In the dependent case the same order bound in the norm and binomial argument of that section gives $O(\log\varepsilon+y)$ for the local closeness. This proves (9), including the trivial smaller exponents.

Above $\alpha+\eta$, for any fixed $\eta>0$, all counted primes of $U,V$ other than 2 and 3 are therefore unramified. They divide $c_*$ and do not divide $Z$ as $F_h,c_h$ are coprime at each position and $Y_i,Y_j$ are coprime. Thus their exponents in $c_*$ are even by $D=\operatorname{sf}(Zc_*)$. Each contributes at least one $\log p$ to the excess in $L_c$ and at least two to $C$. Use the ordinary local bound to integrate above $\alpha+\eta$, omitting 2 and 3, then let $\eta\downarrow0$. The integral lower bound for either pair is

$$
\int_\alpha^1\max(1-u,2(1-\alpha-u))\,du=J/2 .
$$

This proves (8). In particular $\ell\ge2\tau+2J$, and the last line of (7) holds with $J/2$ in place of $L_c$. Since $1-\alpha=\lim(\log r)/y$, the quantitative index bound in §1 follows. At equality in either row of §4 we get $\alpha=1$ and $r=(\log M)^{o(1)}$.

### A separate cost for each position

For $h=i,j$ set

$$
E_h=\prod_{\substack{p\ge5,\ \nu_p(Y_h)=1\\\nu_p(X_h)>1}}p,\qquad
e_h=\lim\frac{\log E_h}{H}.
$$

These limits can be taken on a further subsequence since $E_h\mid c_h$. For $0\le q\le1$, put $K_q=1+q/4$. We claim

$$
\boxed{3\ell-2\tau+q e_h
\ge \frac{b(K_q+b)}{K_q+2b}+(1-q)J/2.} \tag{10}
$$

Let $v=\max(s,s_U,s_V)$. Above $v$, every counted prime $p\ge5$ of $W_h=A_h/G$ divides $a_h$, so $\nu_p(c_h)=\nu_p(Y_h)$. If this is 1, the prime divides $E_h$. Otherwise its log is paid by the excess defining $L_c$. Adding the two real bounds for $n,W_h$ and $m,W_h$ in (4) and integrating above $v$ gives $P+2(e_h+L_c)\ge(1-v)^2$.

Put $A=1-s$ and $B=1-v$, so $A\ge B$. Then

$$
2P+L_c+q e_h\ge(1-q/4)A^2+(q/2)B^2+(1-q)J/2
\ge K_q((A+B)/2)^2+(1-q)J/2.
$$

For the second inequality the larger weight multiplies the larger square. Explicitly, the weighted sum is at least $K_q(A^2+B^2)/2$. The count of $U,V$ is at least $\max(1-u,s+v-2u)$ in the lower limit by (4), since either both receive $s$ or one receives $v$ and the other at least $s$. Thus the rest of (7) contributes at least $b(1+(1-A-B)_+^2)/2$. Minimize $K_q z^2+b(1+(1-2z)_+^2)/2$ at $z=b/(K_q+2b)$ to obtain (10).

At the limiting value in either row, take $q\downarrow0$ in the difference quotient of (10). This gives $e_h\ge b^2/(4(1+2b)^2)$, namely $9/784$ or $9/484$, **at each position separately**. In particular neither $Y_i$ nor $Y_j$ can be square. For $e_h=0$, taking $q=1$ gives $\ell\ge2\tau/3+13/128$ with $b=3/8$, or $\ell\ge2\tau/3+37/245$ with $b=3/5$.

If $r$ is even then $\sqrt\theta$ is a unit in $K$. This is also true if $K$ has a unit of norm $-1$, since in that case the positive norm-one generator is the square of a unit by the real quadratic unit theorem. But $\sqrt\theta=\sqrt{Y_j}+\sqrt{Y_i}$ has reciprocal $\sqrt{Y_j}-\sqrt{Y_i}$. Its integral trace would therefore be $2\sqrt{Y_j}$ or $2\sqrt{Y_i}$, forcing an integer square. This proves that at the limit $r$ must be odd and $K$ has no unit of norm $-1$.

There is also an exact congruence restriction for odd $r$. For $p\mid E_i E_j$ let $\sigma=1$ for $E_i$ and $\sigma=-1$ for $E_j$. Then $p\mid D$ and
$$
(\theta-\sigma)^2=4\theta Y_h,\qquad
\nu_p(\varepsilon-\sigma)=1/2,\qquad p\nmid r,
$$
where $h$ is the corresponding position and $\nu_p(p)=1$. Indeed the first identity gives $\nu_p(\theta-\sigma)=1/2$. The residue of $\varepsilon$ is $\pm1$ and $r$ is odd, so it must equal $\sigma$. Binomial lifting gives $1/2=\nu_p(\varepsilon-\sigma)+\nu_p(r)$ since $p\ge5$ and the first valuation on the right is at least $1/2$. In particular $E_i,E_j$ divide $\operatorname{Tr}(\varepsilon)-2,\operatorname{Tr}(\varepsilon)+2$ respectively, with exponent exactly one at each prime.

## 6. The endpoints

For $k=0$ the additional primitive triple of [the return argument, §5](../gap-return/README.md) has radical at most $128Z^3/(Tg)$ and contains the large exponents of all four slots. For clarity, write $B_0=4Z$, $W_0=4ZR$ and divide the following identity by the common gcd of its three terms.

$$
(B_0+W_0)a_0+2T c_* a_i a_j=(B_0-W_0)b_0 .
$$

Since $\gcd(a_0,b_0)=1$, the common gcd divides $B_0^2-W_0^2$. The loss in each exponent is $O(H)$ apart from halving the exponents when passing from $U,V$ to $a_i,a_j$. The high primes from $n,m$ are distinct and the center is coprime to both endpoints. The high primes from $U,V$ are also distinct. Each counted exponent at $u+\eta$ thus survives at $u$ for fixed $\eta>0$ uniformly on $(0,1-\eta)$. By (4) the number of primes in the divided triple tends to infinity and again the largest log exponent is $O(y)$. The product estimate gives

$$
3\ell-\tau\ge P+b\,\lim_{\eta\downarrow0}\liminf\int_\eta^1\sum_w f_w(u)\,du.
$$

Weight the corresponding bound for $\ell$ by $\lambda\in[3/4,1]$ and $\ell\ge2\tau+2P+C$ by $1-\lambda$. Put
$$
A=\lambda b/3,\quad B=2-5\lambda/3,\quad C'=1-\lambda,\qquad v=\max(t,s_U,s_V).
$$
Thus after subtracting $B\tau$ we have weights $A$ on the sum of counts, $B$ on $P$ and $C'$ on $C$. By (4) the two pair sums are at least $\max(1-u,2s-2u)$ for $U,V$ and $\max(1-u,s+v-2u)$ for $n,m$ in the pointwise lower limit. Define

$$
F(s,v)=A\left(1+\tfrac12(2s-1)_+^2+\tfrac12(s+v-1)_+^2\right)
+\tfrac B2(1-s)^2+\tfrac{C'}2(1-v)^2 .
$$

We have $\ell-B\tau\ge F(s,v)$ by integrating the pair bounds, counting both $n,m$ above $s$ for $P$ and both $U,V$ above $v$ for $C$.

If $s>v$ we can add $B((1-v)^2-(1-s)^2)/8$ to this lower bound. On $v<u<s$ put $a=(1-u)/2$. The additional count $f_{w_2}$ is available for $P$ since $t\le v$. If $f_{w_2}\ge a$, we may add $Ba/2$. Otherwise, in the limiting counts let $f_{w_2}=a-z$, $z>0$. Since $s-u\le f_{w_2}<a$, the baseline in both pair bounds is $2a$. Each of $U,V$ has count at least $a+z$ by the mixed pairs in (4), while the sum for $n,m$ is at least $2a$. Therefore the available extra is at least $B(a-z)+2(A+C')z\ge Ba/2$ since $2(A+C')\ge B/2$ for the stated parameters. Integrate over $(v,s)$ as in §2. This proves the gain.

The resulting function on each half-plane is convex, since the coefficients of both ordinary squares remain nonnegative and each squared positive part is convex. On the diagonal it is minimized at

$$
s=v=z_\lambda=\frac{4A+B+C'}{8A+B+C'}.
$$

For $s\le v$ the partial derivative in $v$ at that point is $(B-3C')(1-z_\lambda)/4\ge0$. For $s\ge v$ the added term changes that derivative to $-3C'(1-z_\lambda)/4\le0$. In each region the $s$ derivative is the opposite. Both supporting planes thus prove the same global lower bound
$$
\ell\ge B\tau+2A z_\lambda .
$$

For $b=3/5$ take $\lambda=45/16-45\sqrt{21}/112$ to give (2). For $b=3/8$ take $\lambda=9/5-9\sqrt{39}/65$ to get
$$
\ell\ge(3\sqrt{39}/13-1)\tau+(72-9\sqrt{39})/100.
$$

## 7. Reproduction and limits

Run `python3 check.py` with Python 3 and SymPy. The [checker](check.py) and [output](check.log) cover symbolic coefficients, finite pointwise tests, Pell identities and sample local calculations in the appendix. They cannot establish the analytic input. The $5/3$ step and the transfer to matching triples both need independent mathematical review.

The necessary conditions in §§4–5 leave open the case of odd Pell index, large fundamental unit and substantial products $E_i,E_j$. No contradiction for that full regime has been shown.
