# Erdős #850 | How often can the same ratio occur?

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the argument and ran the checks. Independent mathematical review is pending.

## 1. Statement

Call $(N,M,k)$ a configuration if $M>N\ge3$ are integers, $k\in\{-1,1\}$, and for each $h=-1,0,1$ the integers $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors. The shifts other than $k$ are a consecutive pair $i<j$. Put
$$
\Delta=M-N,\qquad R=\frac{\Delta^2}{Y_iY_j}=\frac WZ,\qquad
\gcd(W,Z)=1,\qquad x=\log M,\qquad y=\log x,\qquad H(M)=y^2/\log y.
$$
Here $0<W<Z$. All logs are natural. We allow both choices of $k$ when comparing configurations.

**Theorem.** Fix an integer $d\ge2$. Suppose $d$ distinct configurations have the same rational number $R$. Write $M_1$ for their smallest upper center. As $M_1\to\infty$ we propose
$$
\boxed{\log Z\ \ge\ (\kappa_d-o(1))H(M_1),\qquad
\kappa_d=\frac{b(d+1+2b)}{3(d+1+4b)}.} \tag{1}
$$
There is no bound on the other centers relative to $M_1$ in the hypotheses. The common rational number may vary with the group of configurations. For any one fixed $R$, the earlier one-configuration bound already implies finiteness.

| Valuation product input | $b$ | Earlier $\kappa_1$ | $\kappa_2$ | $\kappa_3$ | Limit of $\kappa_d$ |
|---|---:|---:|---:|---:|---:|
| Pastén, $8/3$ | $3/8$ | $11/112$ | $5/48$ | $19/176$ | $1/8$ |
| Proposed $5/3$ input | $3/5$ | $8/55$ | $7/45$ | $13/80$ | $1/5$ |

In particular a configuration with $\log Z/H(M)\le \kappa_2-\eta$ for a fixed $\eta>0$ and sufficiently large $M$ has **no other configuration with the same $R$ and upper center at least $M$**. Applied to the smaller center this excludes repetition near the earlier limit. For two equal Pell indices we get the stronger coefficients $19/176$ and $13/80$ in place of $\kappa_2$ by §5. This covers the two overlapping triples of a hypothetical match of length four, taking their common central pair. Section 5 also imposes quantitative divisibility constraints on all the indices if (1) is sharp.

* The [inverse lifts](LIFTS.md) treat all residue directions of the auxiliary equation, including imprimitive solutions. At fixed $R$ and fixed ordered square classes, integrality requires a single congruence. A divisibility formula tracks exact doubling through powers of the unit. A separate gap estimate covers every representation when $W<D$.
* The [doubling calculation](DOUBLING.md) gives extra requirements on primes of doubled multiplicity for a **single** configuration near $\kappa_1$ if either consecutive pair has an appropriate nontrivial index divisor.

None of these results excludes the first configuration for a given $R$. We have no proof of the existence or nonexistence of matching triples.

## 2. Inputs for a single configuration

We specify the dependencies to separate the new comparison from the analytic inputs. We use [PR 104, §§2–5 at the submitted revision](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md), including the threshold and Pell estimates referenced there. The first row uses [Pastén, Theorems 2.1 and 2.5](https://arxiv.org/pdf/2312.03566#page=3) and the local unit estimates. The second additionally uses the [restricted valuation product estimate](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/CM.md) following [Zhang's preprint](https://ryzfsu.github.io/html/abc-valuation-product-5over3/). That step and the previous applications remain subject to review.

Define
$$
\begin{gathered}
n=X_k,\quad m=Y_k,\quad g_h=\gcd(X_h,Y_h),\quad g=g_k,\quad
T=2\Delta/(g_{-1}g_0g_1),\\
F_h=Y_h/\gcd(Y_h,X_h^2),\quad c_h=g_h/\gcd(g_h,Y_h/g_h),\quad c_*=c_i c_j .
\end{gathered}
$$
Since $Y_i,Y_j$ are coprime and $X_h\equiv-\Delta\bmod Y_h$, the reduced denominator is exactly $Z=F_iF_j$. The identities $c_hY_h=F_h g_h^2$ and the definition of $T$ give
$$
4W=T^2 g^2 c_* . \tag{2}
$$
Here $T$ is integral since the three gcds divide $\Delta$ with overlap at most 2. Every prime of $nm$ divides $g$ by matching.

Let $D=\operatorname{sf}(Y_iY_j)=\operatorname{sf}(WZ)$, where $\operatorname{sf}$ is squarefree part. The product of two positive consecutive integers is nonsquare. Thus $\lambda=\sqrt R$ generates $K=\mathbb Q(\sqrt D)$. Both are common to all configurations at this $R$. Write
$$
\theta=Y_i+Y_j+2\sqrt{Y_iY_j}=\varepsilon^r
$$
for the least totally positive unit $\varepsilon>1$ of the full integer ring at the positive real embedding and a positive integer $r$. In fact $\theta$ has integral trace and norm one.

On sequences with $\log Z=O(H(M))$ pass to limits for the following single-configuration quantities, with $\operatorname{rad}$ denoting the product of distinct prime divisors.
$$
\begin{gathered}
l=\lim\frac{\log Z}{H(M)},\qquad \gamma=\lim\frac{\log r}{y},\qquad
s=\lim\max\left(\{0\}\cup\left\{\frac{\log(\nu_p(w)/p)}{y}:w=n,m,\ p\mid w\right\}\right),\\
E=2\log T+2\log g+\log(c_*/\operatorname{rad}(c_*)),\qquad
I(s)=\frac{1+(2s-1)_+^2}{2}.
\end{gathered}
$$
Here $(z)_+=\max(z,0)$. We use the following consequences of (4), (7) and (8) of PR 104.
$$
\begin{aligned}
3l&\ge\lim E/H(M)+b I(s),\\
3l&\ge(1-s)^2+b I(s),\qquad l\ge2\gamma^2,\\
\liminf(f_n(u)+f_m(u))&\ge1-u,\qquad
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>\exp(uy)\},\quad 0<u<1 .
\end{aligned} \tag{3}
$$
In the second line the index estimate follows from $l\ge2J$ there and $J\ge\gamma^2$. The lower bound involving $s$ gives $l\ge \kappa_1>0$. For any fixed $\eta>0$ write
$$
S=\{p\ge5:\max(\nu_p(n),\nu_p(m))>\exp((s+\eta)y)\}.
$$
Then
$$
\liminf\frac1{H(M)}\sum_{p\in S}\log p\ \ge\ \frac{(1-s-\eta)_+^2}2. \tag{4}
$$
Indeed, integrate the last line of (3) above $s+\eta$ using Fatou. The two counts there are disjoint for large $M$ since $\log g=O(H(M))$, and removing 2 and 3 costs $o(1)$. A prime of exponent $a$ contributes at most $(\log a-(s+\eta)y)_+/H(M)$ to the integral. The definition of $s$ bounds this by $\log p/H(M)$ eventually.

## 3. Separating high valuations in different configurations

Use subscripts $\nu=1,\ldots,d$ for configurations, with $M_\nu\ge M_1$. Put $H_\nu=H(M_\nu)$. To prove (1) and the refinements below it suffices to study subsequences with
$$
\ell=\lim\log Z/H_1 < b/3 .
$$
All the target constants for finite $d$ are strictly below $b/3$. By $l\ge \kappa_1$ in §2 the ratios $H_\nu/H_1$ are bounded. After passing to a subsequence,
$$
y_\nu/y_1\longrightarrow h_\nu\ge1,\qquad
H_\nu/H_1\longrightarrow h_\nu^2,\qquad l_\nu=\ell/h_\nu^2 .
$$
Indeed $y^2/\log y$ grows at least linearly for large $y$, and bounded ratios of the $y$'s give $\log y_\nu/\log y_1\to1$. Use (3) and $b\le3/5$ to obtain
$$
\lim \log r_\nu/y_1=h_\nu\gamma_\nu\le\sqrt{\ell/2}<1/3,\qquad
(1-s_\nu)^2\le3l_\nu-b/2<b/2,\qquad s_\nu>2/5 .
\tag{5}
$$
In particular $D\ne2$ eventually. Otherwise the field is fixed on a subsequence and $\log\theta_1=x_1+O(1)$ gives $\log r_1/y_1\to1$.

**Separation lemma.** For large enough $M_1$, a prime cannot occur with exponent greater than $\exp(2y_1/5)$ in an entry of $\{n_\nu,m_\nu\}$ and also in an entry of $\{n_\mu,m_\mu\}$ for $\nu\ne\mu$.

To prove this, use the identities, with the configuration subscript temporarily suppressed,
$$
4\theta m=\theta^2+6k\theta+1,\qquad
4\theta n=(1-\lambda)\theta^2+6k\theta+(1+\lambda).
\tag{6}
$$
Indeed $4\Delta=\lambda(\theta-\theta^{-1})$. All roots of the two quadratics in (6) lie in $\mathbb Q(\lambda,\sqrt2,\sqrt{8+R})$, of degree at most eight, and have absolute logarithmic height $O(H_1)$. Their magnitudes at the chosen real embedding and their signs are
$$
\begin{array}{c|c|c}
 &\text{magnitudes}&\text{sign}\\ \hline
m&C=3+\sqrt8,\quad C^{-1}&-k\\
n&A=(3+\sqrt{8+R})/(1-\lambda),\quad B=(1+\lambda)/(3+\sqrt{8+R})&-k .
\end{array}
$$
Here $A>C>1>B>C^{-1}$. For the last strict inequality use $\sqrt{8+\lambda^2}-\sqrt8<\lambda$.

Suppose a prime $p$ occurs as in the lemma. Use a single extension of $\nu_p$, normalized by $\nu_p(p)=1$, to this common field. Since $\theta_\nu$ is a unit, factoring (6) gives one root $a_\nu$ with
$$
\nu_p(\varepsilon^{r_\nu}-a_\nu)\ge\tfrac12\exp(2y_1/5)-O(H_1).
$$
The possible valuation of the leading coefficient is covered by the error. The same holds for some $a_\mu$. Both roots are local units. Put $q=\gcd(r_\nu,r_\mu)$. Raising to positive integral powers preserves at least this precision, so the difference
$$
a_\nu^{\,r_\mu/q}-a_\mu^{\,r_\nu/q}
$$
has at least the same valuation. Its height is $O((r_\nu+r_\mu)H_1)$. A nonzero algebraic number $z$ of degree at most eight has $\nu_p(z)\log p\le8h(z)$ when the valuation is positive, by the height of $1/z$. Thus (5) forces
$$
a_\nu^{\,r_\mu/q}=a_\mu^{\,r_\nu/q}. \tag{7}
$$

For two roots of the same type, both magnitudes must be on the same side of one, hence identical. Equation (7) gives $r_\mu=r_\nu$. Its exponents are then both one, so the signs force $k_\mu=k_\nu$. But $r,k,R$ determine $m,n$ by (6) and thus the entire configuration. For roots of different types apply an automorphism that fixes $\sqrt2$ and changes the sign of $\lambda$. It exists since $D\ne2$, by extending the automorphism of the biquadratic subfield. It fixes the $m$ root and sends the magnitude of the $n$ root into $\{1/A,1/B\}$, by reciprocity of the polynomial with $\lambda$ replaced by $-\lambda$. This set is disjoint from $\{A,B\}$ since $AB=(1+\lambda)/(1-\lambda)>1$ and neither magnitude is one. This contradicts (7), finishing the proof.

## 4. Counting the shared prime factors of the numerator

By (5) and the lemma the sets $S_\nu$ of (4) are pairwise disjoint. Write $L_\nu=\sum_{p\in S_\nu}\log p$. Such primes divide $g_\nu$ by matching, so $p^2\mid W$ by (2). In the expression $E_\nu$ they contribute at least $2\log p$ each. In every other $E_\mu$ they contribute at least $\log p$ each. Indeed either $p\mid T_\mu g_\mu$ or $p^2\mid c_{*,\mu}$ by (2). Consequently
$$
E_\nu\ \ge\ 2L_\nu+\sum_{\mu\ne\nu}L_\mu. \tag{8}
$$
Sum the first line of (3) in units of $H_1$ and use (4), then let $\eta\downarrow0$. This gives
$$
3d\ell\ge\sum_{\nu=1}^d h_\nu^2
\left[\frac{d+1}{2}(1-s_\nu)^2+b I(s_\nu)\right].
$$
For $K_0>0$ the minimum of $K_0(1-s)^2+b I(s)$ on $[0,1]$ is $b(K_0+b)/(K_0+2b)$, attained only at $(K_0+b)/(K_0+2b)$. This follows by differentiation on the two intervals at $1/2$. Taking $K_0=(d+1)/2$ proves (1).

## 5. Divisibility of the indices

Here is a refinement using the primes for which only one copy of $\log p$ was counted in another configuration. Write
$$
t_{\nu\mu}=\frac{r_\mu}{\gcd(r_\nu,r_\mu)},\qquad
P_t=\frac{C^t-C^{-t}}{2\sqrt2}\in\mathbb Z_{>0},\qquad C=3+2\sqrt2 .
$$
The integer property follows by expanding the powers. If $p\in S_\nu$ and $p\mid c_{*,\mu}$ then, in the residue field at any common place above $p$,
$$
\theta_\nu\equiv-k_\nu C^{\pm1},\qquad \theta_\mu\equiv\pm1.
$$
The first follows from $p\mid m_\nu$ and (6), the second from $p$ dividing one of the two consecutive upper entries of configuration $\mu$ and the identities $(\theta-1)^2=4\theta Y_i$, $(\theta+1)^2=4\theta Y_j$. Comparing powers gives $C^{2t_{\nu\mu}}\equiv1$, hence $p\mid P_{t_{\nu\mu}}$ since $p\ge5$.

**Small quotients.** Suppose that for each $\nu$ there are $e_\nu$ specified other indices $\mu$ with $t_{\nu\mu}=o(H_1)$. For these ordered pairs the above primes have total log at most $\log P_{t_{\nu\mu}}\le t_{\nu\mu}\log C=o(H_1)$. Every other prime in $S_\nu$ contributes at least twice to $E_\mu$ by (2). Summing as in §4 with $K_0=(d+1+e_\nu)/2$ for the term indexed by $\nu$ yields
$$
\boxed{\ell\ge\frac1d\sum_{\nu=1}^d \kappa_{d+e_\nu}.} \tag{9}
$$
If one index is $o(H_1)$, in particular if it is one, this gives at least $(\kappa_d+(d-1)\kappa_{d+1})/d$. For $d=2$ this gives $7/66$ and $229/1440$ respectively if either index equals one. If both indices are equal it gives $\kappa_3$.

**At equality in (1).** Put $s_*=(d+1+2b)/(d+1+4b)$ and $P_*=(1-s_*)^2/2$. The strict minimum in §4 forces $h_\nu=1$ and $s_\nu=s_*$ for all $\nu$. Set
$$
Q_\nu=\gcd_{\mu\ne\nu} t_{\nu\mu}.
$$
We claim
$$
\liminf Q_\nu/H_1\ge P_*/\log C. \tag{10}
$$
For each small fixed $\eta>0$, the total of the nonnegative slacks in (8) divided by $H_1$ has upper limit at most
$$
d(d+1)\left[P_*-(1-s_*-\eta)^2/2\right].
$$
This follows by subtracting the lower bounds (4) from $\sum E_\nu/H_1\le 3d\ell-db I(s_*)+o(1)=d(d+1)P_*+o(1)$. Each $p\in S_\nu$ missing from even one of the other $c_{*,\mu}$ contributes at least $\log p$ to this slack. For every remaining $p$, the simultaneous residue equations imply $C^{2Q_\nu}\equiv1$, hence $p\mid P_{Q_\nu}$. Bound their log sum by $Q_\nu\log C$, use (4) once more and let $\eta\downarrow0$ to prove (10).

The $Q_\nu$ are pairwise coprime. A prime dividing $Q_\nu$ has strictly smaller valuation in $r_\nu$ than in every other index. Also $Q_\nu\mid r_\mu$ for each $\mu\ne\nu$. Thus $\prod_{\nu\ne\mu}Q_\nu\mid r_\mu$ and every index is at least $(P_*/\log C-o(1))^{d-1}H_1^{d-1}$ at equality.

## 6. Checks and scope

Run `python3 check.py` in this directory with Python 3 and SymPy. The [checker](check.py) and [output](check.log) cover the coefficients, local identities, inverse denominators, and the previous finite list of representations. These checks use auxiliary pairs without assuming a global match. They cannot certify the transcendence or valuation estimates. In the previous range, 906 of 1,027 solutions are aligned. Both signs give nonintegral entries for each of the other 121. The second test includes nonfundamental indices and makes no disjointness claim between the two runs. There are also 2,400 tests of propagation of odd doubled primes to higher powers, including 668 with a positive valuation jump. The comparison proof particularly needs review of (7), the simultaneous use of (2) in (8), and the passage to equality in (10).
