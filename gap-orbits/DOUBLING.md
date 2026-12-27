# A larger product of primes with doubled multiplicity for certain odd index divisors

27 December 2026 · Proposed partial results for public review

## 1. Statement

Let $M>N\ge3$ be integers. For each shift $h=-1,0,1$ suppose $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors. Fix consecutive shifts $i<j$ and let $k$ be the remaining shift. Write
$$
\begin{gathered}
F_h=Y_h/\gcd(Y_h,X_h^2),\qquad Z=F_iF_j,\qquad
B_h=\prod_{\substack{p\mid Y_h\\\nu_p(Y_h)=2\nu_p(X_h)}}p,\\
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y.
\end{gathered}
$$
For $L=X$ or $Y$, write $\Theta_L=L_i+L_j+2\sqrt{L_iL_j}=\epsilon_L^{r_L}$, using the least totally positive unit greater than one at this embedding in the full quadratic integer ring. These units have norm one since $L_j-L_i=1$.

Consider a sequence with $M\to\infty$ and $\log Z/H\to\ell=b(1+b)/(3(1+2b))$. The following table gives proposed lower bounds for $\liminf\log(B_iB_j)/H$. The hypothesis in each of the last two columns is that the indicated index has an **odd divisor $d>1$ with $\log d/y\to0$**. The divisor may vary. Each hypothesis suffices on its own.

| Valuation product input | $b$ | $\ell$ | Previous bound | Divisor of $r_X$ | Divisor of $r_Y$ |
|---|---:|---:|---:|---:|---:|
| Pastén, $8/3$ | $3/8$ | $11/112$ | $431/784$ | $943/1568$ | $265/392$ |
| Proposed $5/3$ | $3/5$ | $8/55$ | $481/605$ | $562/605$ | $125/121$ |

We retain the hypotheses and dependencies of [PR 106, §§1, 2 and 6](https://github.com/mateocebrian2-afk/erdos-850-research/blob/be18504b4c7d152728daa6a4ab72283313d0a702/gap-primitive/README.md). In particular the second row uses the proposed $5/3$ valuation product estimate discussed in the [CM appendix of PR 104](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md). These are necessary conditions on a hypothetical sequence. They do not prove the existence of such a sequence or exclude either index outright. For the upper pair PR 104, §5 already forces $r_Y$ odd and $\log r_Y=o(y)$ at this limit. Hence the last column applies whenever $r_Y>1$ along the sequence, by taking $d=r_Y$.

## 2. Saturation and the two equations at the lower center

Pass to a subsequence realizing a finite lower limit $L_B$ for $\log(B_iB_j)/H$, since otherwise the assertions hold immediately. Write
$$
\begin{gathered}
g_h=\gcd(X_h,Y_h),\qquad c_h=g_h/\gcd(g_h,Y_h/g_h),\qquad
n=X_k,\qquad m=Y_k,\\
R=(M-N)^2/(Y_iY_j),\qquad \beta=1-\sqrt R,\qquad
W_h=ZX_h^2/Y_h\quad (h=i,j).
\end{gathered}
$$
We recall the estimates used from PR 106. The identity $\operatorname{rad}(Y_h)=B_h\operatorname{rad}(F_hc_h)$ implies $\log\operatorname{rad}(Y_h)=O(H)$ for $h=i,j$. The same holds for $X_h$ by matching and for $n,m,W_i,W_j$ by §2 there. All these entries have log size $x+O(H)$. The number $ZR$ is integral and $0<R<1$. Thus $\beta$ is a positive quadratic irrational of logarithmic height $O(H)$ with $\beta\ge1/(2Z)$.

Define
$$
\begin{gathered}
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>\exp(uy)\},\qquad 0<u<1,\\
S=f_{W_i}+f_{W_j},\qquad Y=f_{Y_i}+f_{Y_j},\qquad
s=\frac{1+b}{1+2b},\\
G(u)=\max(1-u,2s-2u),\qquad I=\int_0^1G(u)\,du=\tfrac12(1+(2s-1)^2).
\end{gathered}
$$
Here $S,Y$ denote functions depending on the match. At the stated limit PR 106 gives $s_n=s_m=s$, $P=\lim\log g_k/H=(1-s)^2/2$ and $\lim\log(c_ic_j)/H=\ell-2P$. We use
$$
\liminf S(u)\ge G(u),\qquad \int_0^1 S(u)\,du\longrightarrow I. \tag{1}
$$
Indeed the pointwise estimate follows from the real and local transfers. Fatou's lemma gives the lower bound on the integral. The product estimate (4) of PR 106 applied on a subsequence attaining the upper limit gives $b\limsup\int S\le3\ell-2P=bI$.

Two further pointwise estimates are
$$
\liminf Y(u)\ge G(u),\qquad
\liminf(2f_n(u)+S(u))\ge2G(u). \tag{2}
$$
For the first use the ratio of the two consecutive upper entries to get $1-u$ by the real estimate. Both upper entries receive the local transfer $s-u$ from $m$ via $Y_h=m+(h-k)$, as in PR 106 §6. For the second use the real estimates for $n,W_i$ and $n,W_j$, and the local transfers from $m$ to all three entries.

Apply the valuation product inequality to each of $n+(h-k)=X_h$, after arranging signs and dividing by the common gcd, which is at most 2. The argument for (7) of PR 106 gives, for fixed $0<\delta<1$,
$$
L_B+2\ell\ge b\liminf\int_\delta^1(2f_n+S+Y)\,du. \tag{3}
$$
To see the joint lower limit, add the two product inequalities at finite height. The sum of log radicals divided by $H$ is bounded above by
$$
\frac{2\log g_k+\log(B_iB_j)+\log Z+\log(c_ic_j)+O(1)}{H}
\longrightarrow L_B+2\ell.
$$
For each $h$, the three lists above threshold $u+\delta$ for $n,W_h,Y_h$ survive separately at $u$ in that equation, omitting 2. Indeed $2\nu_p(X_h)=\nu_p(W_h)+\nu_p(Y_h)-\nu_p(Z)$, and simultaneous high valuations of $W_h,Y_h$ would force either $\log c_h$ or $\log Z$ to exceed $O(H)$. This justifies adding the counts before taking limits.

## 3. Factoring either consecutive pair

Choose $L=X$ or $Y$ according to the hypothesis. Put $\eta=\epsilon_L^{r_L/d}$, $t=\eta+\eta^{-1}$ and $\sigma_i=1,\ \sigma_j=-1$. Write $P_d(z+z^{-1})=z^d+z^{-d}$ for the integral trace polynomial, given by $P_0=2$, $P_1=X$ and $P_{a+1}=XP_a-P_{a-1}$. Then
$$
4L_h=P_d(t)-2\sigma_h=J_h K_h,\qquad J_h=t-2\sigma_h.
$$
The quotient $K_h$ is a positive integer since $P_d(2\sigma_h)=2\sigma_h$ for odd $d$. Moreover
$$
K_h\equiv P'_d(2\sigma_h)=d^2\pmod{J_h},\qquad
\gcd(J_h,K_h)\mid d^2. \tag{4}
$$
The derivative follows by differentiating the recurrence at 2 and using oddness. Thus the primes above any fixed positive threshold for $J_h,K_h$ are disjoint eventually.

We have $\log\eta=(x+O(H))/d$ and
$$
\frac{4L_h}{J_h^d}=
\frac{(1-\sigma_h\eta^{-d})^2}{(1-\sigma_h\eta^{-1})^{2d}}
=1+O(d/\eta). \tag{5}
$$
For the positive sign the ratio exceeds one since $1-\eta^{-d}>(1-\eta^{-1})^d$. For the negative sign the ratio is below one by the reversed comparison with plus signs.

We detail the real estimate used below. Let $A$ be one of the rational ratios in §§4–5 and $\lambda$ its indicated positive real target of degree at most two and height $O(dH)$. Each $A$ is a monomial in integers of total log radical $O(H)$ with exponents $O(d)$ and $h(A)=O(dx)$, where $h$ denotes absolute logarithmic height. In each application $A\ne\lambda$ and
$$
-\log|1-A/\lambda|\ge\exp((1-o(1))y).
$$
It follows that the union of the primes above threshold $\exp(uy)$ in the participating integers has normalized lower count at least $1-u$. Indeed keep the $l$ primes of this union as generators and combine the remaining powers and $\lambda^{-1}$ into one generator of height $O(dH\exp(uy))$. The positive real quotient differs from one and thus has positive height. By [Pastén, Theorem 2.1(i)](https://arxiv.org/pdf/2312.03566#page=3), as in the [real threshold argument](../gap-height/README.md), taking logs and using the arithmetic-geometric mean gives
$$
(1-u-o(1))y\le l\log(C H/l)+O(\log y).
$$
The last product with $l$ is zero when $l=0$. Here $\log d=o(y)$ absorbs the varying exponents and the target height. This gives the claimed lower count, since $l\le c y/\log y$ for fixed $c<1-u$ would make the right side at most $(c+o(1))y$.

## 4. A divisor of the lower index

Take $L=X$. Since $X_h/Y_h=\beta+O(1/M)$, we have
$$
\frac{4X_h}{W_h}=\frac4{Z\beta}\left(1+O(Z/M)\right).
$$
Use the following two ratios and targets.
$$
\begin{array}{c|c}
A & \lambda\\ \hline
J_h^d/W_h & 4/(Z\beta)\\
K_h^d/W_h^{d-1} & (4/(Z\beta))^{d-1}
\end{array}
$$
Both targets are irrational since the two conjugates of $\beta$ are positive and distinct. The relative errors are $O(d/\eta+dZ/M)$ by (5) and
$$
\frac{K_h^d}{W_h^{d-1}}=
\left(\frac{4X_h}{W_h}\right)^{d-1}\frac{4X_h}{J_h^d}.
$$
Their negative log errors have the size required in §3. Apply that estimate to the two unions of high primes for $(J_h,W_h)$ and $(K_h,W_h)$.

A high prime of either factor outside the high list for $W_h$ must enter the high list for $Y_h$. Indeed, except at 2, its valuation in $X_h$ exceeds $\exp(uy)$, and $2\nu_p(X_h)\le\nu_p(W_h)+\nu_p(Y_h)$. By (4) the two sets outside the $W_h$ list are disjoint. Counting the $W_h$ list twice and the $Y_h$ list once therefore yields
$$
\liminf(2 f_{W_h}(u)+f_{Y_h}(u))\ge2(1-u).
$$
Summing and using (1)–(2) gives
$$
\liminf(Y+2S)\ge\max(3G,4(1-u)).
$$
For fixed $\delta$, add $2S$ inside the integral in (3) and subtract its integral outside. The subtraction costs at most $2I$ in the limit by (1). Apply Fatou's lemma to $(2f_n+S)+(Y+2S)$ and let $\delta\downarrow0$. This gives
$$
L_B+2\ell\ge b\int_0^1\max(3G(u),4(1-u))\,du
=b\left(2+(3s-2)^2\right).
$$
Indeed the excess above $4(1-u)$ is $(6s-4-2u)_+$, and $2/3<s<1$ for both inputs. This proves the lower index column.

## 5. A divisor of the upper index

Take $L=Y$. The ratio $K_h/J_h^{d-1}$ is the left side of (5). It differs from its target 1 and has the required precision. Every odd prime of its two factors above threshold occurs above that threshold in $Y_h$ itself. Thus §3 gives $\liminf f_{Y_h}(u)\ge1-u$ separately for each $h$. Using (2)–(3) and Fatou's lemma now yields
$$
L_B+2\ell\ge b(2I+1).
$$
This gives the last column. The bounds concern products of distinct primes at which the upper valuation is exactly twice the lower one. They do not force the count of such primes to tend to infinity.
