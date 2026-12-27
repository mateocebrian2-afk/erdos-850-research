# Erdős #850 | Excluding small divisors of the Pell index at the limiting bound

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed this argument and ran the checks. Independent mathematical review is pending.

## 1. What changes

Take integers $M>N\ge3$ with $X_h=N+h$, $Y_h=M+h$ having the same prime divisors for each $h=-1,0,1$. Take two **consecutive** shifts $i<j$ and let $k=\pm1$ be the remaining shift. Write
$$
\begin{gathered}
\Delta=M-N,\quad g_h=\gcd(X_h,Y_h),\quad F_h=Y_h/\gcd(Y_h,X_h^2),\quad
T=2\Delta/(g_{-1}g_0g_1),\quad Z=F_iF_j,\\
n=X_k,\quad m=Y_k,\quad g=g_k,\quad R=\Delta^2/(Y_iY_j),\quad
x=\log M,\quad y=\log x,\quad H=y^2/\log y.
\end{gathered}
$$
The logs are natural and the estimates concern sufficiently large $M$. Write $D=\operatorname{sf}(Y_iY_j)$ for the product of the primes of odd exponent. Let $\varepsilon>1$ be the least totally positive unit greater than one at the given embedding of the full integer ring of $\mathbb Q(\sqrt D)$. Define the positive index $r$ by
$$
\theta=Y_i+Y_j+2\sqrt{Y_iY_j}=\varepsilon^r.
$$
This is a totally positive unit since $Y_j-Y_i=1$.

**A. The small divisors 2 and 3.** We propose
$$
\boxed{\gcd(r,6)>1\quad\Longrightarrow\quad
\log Z\ge2\log T+(3/8-o(1))H.} \tag{1}
$$
The [proof with two elliptic curves](CURVES.md) gives $\log\operatorname{rad}(m)\ge(3/16-o(1))H$ using only the upper triple. It uses results from Pastén's published work and a normalization of the multiplicities. A shorter argument without this normalization gives $3/11$ in (1). Both use just the fixed-field part of [the analytic appendix](THRESHOLD.md).

**B. Primes allowed to grow.** Suppose some prime $q\mid r$ satisfies $\limsup(\log q)/\log y\le\eta<1/2$ along a sequence. Write
$$
c=\frac1{1+2\eta},\qquad K=1+b(c-1/2).
$$
Then we propose
$$
\boxed{\log Z\ge \tfrac23\log T+
\left(\frac{b(K+b)}{3(K+2b)}-o(1)\right)H.} \tag{2}
$$

| Input for products of valuations | Unrestricted coefficient | $q\le y^{1/4}$ | Fixed prime or $q=y^{o(1)}$ |
|---|---:|---:|---:|
| $8/3$ from Pastén, $b=3/8$ | $11/112$ | $23/232$ | $25/248$ |
| $5/3$ input, $b=3/5$ | $8/55$ | $17/115$ | $19/125$ |

The estimates are strict improvements over the corresponding unrestricted coefficients. The second row depends on the $5/3$ argument, including its preprint inputs, described in [PR 104 at the submitted revision](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md) and its [CM appendix](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md). The first row uses [Pastén, Theorem 2.5](https://arxiv.org/pdf/2312.03566#page=4) for that step. Formula (1) is independent of both rows.

**Consequence.** If $\log Z/H$ tends to the unrestricted coefficient in the applicable row, then for every fixed $\delta>0$, eventually
$$
r=1\quad\text{or}\quad P^-(r)>y^{1/2-\delta},
$$
where $P^-$ denotes least prime divisor for $r>1$. The same follows for saturation after subtracting $(2/3)\log T$. Section 3 describes the resulting restriction on the fundamental trace. Section 4 shows that finite prescriptions of the two ramified signs and arbitrarily large multiplicity changes can coexist. This leaves an unrestricted match open, including the case $r=1$.

## 2. Using the third position by itself

Put $P_0=2$, $P_1=X$, $P_{a+1}=XP_a-P_{a-1}$, so $P_a(z+z^{-1})=z^a+z^{-a}$. The key observation for $q\mid r$ is
$$
t=\operatorname{Tr}(\varepsilon^{r/q})\in\mathbb Z,\qquad
4m=P_q(t)+6k,\qquad \log t=x/q+O(1). \tag{3}
$$
Indeed $\operatorname{Tr}\theta=4m-6k$. This makes a high-exponent count available for $m$ alone.

Here are the exact inputs used from [§§2–3 of the preceding note](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md). Define
$$
c_h=g_h/\gcd(g_h,Y_h/g_h),\quad c_*=c_i c_j,\quad
A_h=ZX_h^2/Y_h,\quad G=\gcd(A_i,A_j),\quad U=A_i/G,\quad V=A_j/G .
$$
Valuations give $c_hY_h=F_hg_h^2$ and $T^2g^2c_*=4ZR<4Z$. Matching gives $\operatorname{rad}(m)\mid g$. Thus for (2) we may assume $\log Z=O(H)$, since $T^2<4Z$. In particular $\log\operatorname{rad}(m)=O(H)$.

Write $f_w(u)=(\log y/y)\#\{p:\nu_p(w)>\exp(uy)\}$ for $w=n,m,U,V$ and $0<u<1$. Pass to subsequential limits $\ell,\tau,P$ for $\log Z,\log T,\log g$ divided by $H$ and put
$$
s=\lim\max\left(0,\max_{w=n,m}\max_{p\mid w}\frac{\log(\nu_p(w)/p)}y\right)\in[0,1].
$$
We use the following three inputs.

1. For distinct slots $w,w'$ the lower limit of $f_w+f_{w'}$ is at least $1-u$. For $U,V$ their sum also has lower limit at least $2s-2u$ by the local transfers.
2. For each fixed $\epsilon>0$, the integral of $f_n+f_m$ above $s+\epsilon$ is at most $\log g/H$ eventually. Use $\log p\ge\log\nu_p(w)-(s+\epsilon)y$ and the disjointness of high primes since $\log g=O(H)$.
3. The product estimate on $U+(V-U)=V$ yields
$$
3\ell-2\tau\ge2P+b\liminf\int_0^1(f_U+f_V)\,du.
$$
Indeed its radical is at most $2Z^2c_*\le8Z^3/(Tg)^2$. The integrated counts are bounded by the log product of exponents divided by $H$.

By (3) and [the threshold argument](THRESHOLD.md), $\liminf f_m(u)\ge c(1-u)$. For $u>s$ put $z=1-u$. With counts interpreted as pointwise limits along a further subsequence attaining the relevant lower limit, we have
$$
\begin{aligned}
2(f_n+f_m)+b(f_U+f_V)
&=2(1-b)(f_n+f_m)+2b f_m+b(f_n+f_U)+b(f_n+f_V)\\
&\ge (2+2bc)z.
\end{aligned}
$$
This uses only nonnegative combinations. In the integrals, add the two counts from input 2 to the integrand in input 3 with weight two above $s+\epsilon$ before applying Fatou's lemma. Let $\epsilon\downarrow0$. Below $s$ keep the lower bound $b\max(1-u,2s-2u)$, whose first argument dominates above $s$. Hence, writing $z_+=\max(z,0)$,
$$
3\ell-2\tau\ge K(1-s)^2+\tfrac b2(1+(2s-1)_+^2).
$$
The minimum occurs at $s=(K+b)/(K+2b)$ and equals $b(K+b)/(K+2b)$. This proves (2). The coefficient increases strictly with $K$. At $\eta=1/2$ the argument would give $K=1$, explaining the threshold in the consequence.

## 3. Simultaneous signs and exact powers

At saturation $\gcd(r,6)=1$ eventually. Write $t_0=\operatorname{Tr}\varepsilon$. Then $t_0=4a+2$ with $a\ge1$. In fact $P_r(t_0)=4m-6k\equiv2\bmod4$. An odd input gives an odd output when $3\nmid r$, by the recursion modulo two. For input divisible by four an odd index gives output divisible by four. Thus
$$
\varepsilon=2a+1+2\sqrt{a(a+1)},\qquad
Y_i=a\,u_r^2,\quad Y_j=(a+1)v_r^2,
$$
where
$$
u_r=\varepsilon^{-(r-1)/2}\frac{\varepsilon^r-1}{\varepsilon-1},\qquad
v_r=\varepsilon^{-(r-1)/2}\frac{\varepsilon^r+1}{\varepsilon+1}.
$$
The sums are rational integers by inversion symmetry and integrality. Squaring proves the formulas. For $r>1$ and $P^-(r)>3$, every prime of $u_rv_r$ is at least $P^-(r)$. Indeed reduce the geometric sums for $\varepsilon$ or $-\varepsilon$ at a prime above $p$. Either $p\mid r$ or a nontrivial order divides both $r$ and $p^2-1$. In the latter case a prime factor of $r$ divides $p-1$ or $p+1$. For odd $p$ both are even, giving $p\ge2P^-(r)-1$, and $p=2$ would force $3\mid r$. For $r=1$ the sums equal 1. In particular at the limit the upper valuations at every prime $p\le y^{1/2-\delta}$ agree with those of $a,a+1$, for every fixed $\delta>0$ eventually.

There is also a simultaneous congruence with an exact valuation at each prime. For any odd $r$ set
$$
K_0=\sqrt{Zc_*/D},\quad W_f=(\varepsilon-\varepsilon^{-1})/\sqrt D,\quad
W_r=(\theta-\theta^{-1})/\sqrt D,\quad Q=Z(1-R).
$$
All four quantities are integers. Indeed $D=\operatorname{sf}(Zc_*)$, and $Q=A_j-A_i$ by expansion. Define
$$
E_h=\prod_{\substack{p\ge5,\ \nu_p(Y_h)=1\\\nu_p(X_h)>1}}p.
$$
Under saturation of $\log Z/H$ the preceding note, §5, requires $\liminf\log E_h/H\ge9/484$ separately for both signs under the $5/3$ input, or $9/784$ under the older input. For $\sigma=1$ at $i$ and $\sigma=-1$ at $j$, the exact condition for each $p\mid E_h$ is
$$
\boxed{\nu_p(Q W_r-2\sigma TgK_0)=\nu_p(X_h)-1.} \tag{4}
$$
In particular the same integer $rZW_f$ satisfies
$$
rZW_f\equiv2TgK_0\pmod{E_i},\qquad
rZW_f\equiv-2TgK_0\pmod{E_j}. \tag{5}
$$

To prove (4), set $L=Tgc_*/(2K_0)$. We have
$$
W_r=4K_0g_i g_j/c_*,\quad 4\Delta=L W_r,\quad L^2=DR,\quad
\operatorname{Tr}\theta=2\sigma+L W_r+4X_h .
$$
Subtract $(2\sigma+L W_r)^2$ from $(\operatorname{Tr}\theta)^2=4+D W_r^2$ to obtain
$$
\frac{c_*}{K_0^2} W_r(Q W_r-2\sigma TgK_0)
=4 X_h(\operatorname{Tr}\theta+2\sigma+L W_r).
$$
At $p\mid E_h$, $c_*$ has valuation one, $p\mid D$, $p\nmid ZK_0W_r$, and the parenthesis on the right is $4\sigma\bmod p$. This proves (4). In the ramified residue field $\varepsilon\equiv\sigma$ since its norm is one and $r$ is odd. The quotient $(\varepsilon^r-\varepsilon^{-r})/(\varepsilon-\varepsilon^{-1})$ is an integer sum of $r$ even powers, so $W_r\equiv rW_f\bmod p$. Also $Q\equiv Z\bmod p$. This proves (5).

## 4. Why testing only finitely many primes leaves a gap

Here is a local construction for any **fixed odd** $r$, including 1. Choose any two disjoint finite sets of primes $p\ge5$ not dividing $r$. At each prime prescribe the corresponding sign, upper valuation one and any lower valuation $e_p\ge2$. One can also require matching of prime support at all three shifts for any additional finite list of primes. Infinitely many pairs of centers realize these local requirements with **exact** Pell index $r$ and no unit of norm $-1$ in the field. This construction asserts neither global matching nor the required small size of $Z$.

Indeed choose $a$ by the Chinese remainder theorem with $a\equiv p\bmod p^2$ for the first group and $a+1\equiv p\bmod p^2$ for the second. Use $\varepsilon_a=2a+1+2\sqrt{a(a+1)}$ and form the upper pair from $\varepsilon_a^r$ as in §3. These are consecutive integers, determining $M$. The corresponding $u_r$ or $v_r$ is a unit at the selected prime, by reduction of the sum to $\pm r$ at the ramified prime. Thus each selected upper valuation is exactly one.

We may ensure $\varepsilon_a$ is the least totally positive unit. Among $a\le A$ at most $O(\sqrt A\log A)$ can be excluded by proper powers. If $\varepsilon_a=\eta^b$ for a smaller totally positive unit $\eta>1$ and $b\ge2$, then $b=O(\log A)$ since $\operatorname{Tr}\eta\ge3$, and $\operatorname{Tr}\eta=O(\sqrt A)$. Each trace and exponent determines at most one $a$. Also omit $a$ with $a$ or $a+1$ square. If a norm $-1$ unit existed, the positive generator would be the square of a unit, whose trace would be $2\sqrt a$ or $2\sqrt{a+1}$ up to sign, an impossibility. Both omissions leave infinitely many $a$ in the prescribed progression.

Choose $N$ by imposing $N+h\equiv p^{e_p}\bmod p^{e_p+1}$ at the selected primes and $N\equiv M\bmod p$ at the additional primes. For large $M$ the interval $(M/2,M)$ contains a solution because the combined modulus is fixed. Each selected prime is absent from both other positions of each triple. Thus the supports match at all tested primes.

Even both directions of multiplicity change can be imposed at $k$ at two further suitably chosen primes. The nonconstant polynomial $P_r(4a+2)+6k$ has infinitely many prime divisors among its values by Schur's elementary argument. Indeed for any finite list with product $B$, taking $a=a_0+jBf(a_0)$ for this polynomial $f$ with $f(a_0)\ne0$ gives $f(a)/f(a_0)\equiv1\bmod B$ and unbounded absolute value. Avoid the discriminant and all primes used earlier, choosing two different primes. These roots are simple since the critical values of $P_r$ are among $\pm2$. Lift each root to give any specified positive valuation of $m$ by choosing a residue one power beyond that valuation. Impose these congruences on $a$ before the sparse exclusions, and prescribe the corresponding valuations of $n$ independently by CRT. This permits an increase at one prime and a decrease at the other.

Consequently the finite signs and selected changes alone do not rule out the odd index. A global argument must use more information, for instance the support at the other divisors of $u_r v_r$, or the size constraint on $Z$. The quotient $T$ is always integral, since each gcd divides the gap and only the two endpoint gcds can share a factor, at most 2. This construction leaves its size uncontrolled. A [separate construction](../gap-balance/LOCAL.md) achieves $T=1$ with all six indices one.

## 5. Checks and scope

Run `python3 check.py` in this directory with Python 3 and SymPy. The [program](check.py) and [output](check.log) check the algebra, optimization, sample index calculations, and finite local constructions. They cannot verify the analytic estimates. Review of the growing-degree lattice argument in THRESHOLD.md and the normalized use of Pastén's formula in CURVES.md is requested. No numerical height cutoff or solution of Erdős #850 is claimed.
