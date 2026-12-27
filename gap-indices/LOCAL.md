# Erdős #850 | An effective square-root bound when 2 or 3 changes

27 December 2026 · Proposed partial result for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the argument and ran the numerical checks. Independent mathematical review is pending.

## 1. Statement

Use the hypotheses of [PR 117, §1](../gap-nine/README.md). Let $M>N\ge3$ be integers such that $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors at $h=-1,0,1$. Take consecutive shifts $i<j$, leaving the endpoint $k$. Put
$$
g_h=\gcd(X_h,Y_h),\qquad F_h=Y_h/\gcd(Y_h,X_h^2),\qquad Z=F_iF_j,
$$
$$
n=X_k,\quad m=Y_k,\quad g=g_k,\quad x=\log M,\quad L=\log(4Z).
$$
All logarithms are natural. Suppose $Z\le M^{1/100}$, $n=g a^2$, $m=g b^2$ for coprime positive integers $a,b$, and exactly eight distinct primes change multiplicity at some shift.

**Proposed theorem.** At every height, if 2 or 3 changes, then
$$
\boxed{x<10^6L^2.} \tag{1}
$$
In particular, $x\ge10^6L^2$ forces at least ten distinct primes in total, since both 2 and 3 occur and both are then unchanged. This applies eventually whenever $\log Z=o(\sqrt{x})$.

This strengthens part B of PR 117, removing the factor $1+\log(4x)$. The new step uses the equation for the common difference to produce a quadratic target at the changing prime itself. The proof uses no ineffective height threshold. It leaves open the rest of the range $Z\le M^{1/100}$ and the general problem.

## 2. Selecting the small prime

Choose $p=2$ if 2 changes. Otherwise choose $p=3$ if 3 changes. We use the all-height reductions in [PR 115, §2](../gap-escape/README.md) and [PR 117, §2](../gap-nine/README.md). In particular $M>2^{800}$ and $g\le2\sqrt Z$, so
$$
x>552,\qquad L<x/80,\qquad \log g\le L/2.
$$
Write $t_h=h-k$ for $h=i,j$, so $t_it_j=2$ and $S=t_i+t_j=-3k$. Then
$$
Z(m-n)^2=W(m+t_i)(m+t_j),\qquad W\in\mathbb Z,\quad 0<W<Z. \tag{2}
$$

There are four retained rising primes and four selected extremes. The latter are the distinct bases $P_1,P_2,P_3,P_4$ of the powers in $X_i/g_i,X_j/g_j,n/g,m/g$, respectively, after removing the smaller duplicated power of 2 if necessary. We have
$$
P_1P_2(P_3P_4)^2<4Z.
$$
The only possible overlap in these four integers is between a fall in the pair and a rise at $k$. In particular $n/g$ is always a power of $P_3$. If 2 is not a selected fall in the pair, $m/g$ is a power of $P_4$ as well. Each selected power remaining at $k$ exceeds $M^{0.96}$, and each selected power remaining in the pair exceeds $M^{0.46}$. Classify 2 by its selected occurrence when it changes at both endpoints.

We first treat the four extreme roles of $p$. In each row of the table $T/g=q^d$ for an integer $d>0$. Here and below $q$ denotes the other prime used in a comparison.

| Selected role of $p$ | $T$ | $q$ | Target $\xi$ |
|---|---|---|---|
| Fall in the pair at $h=i$ or $j$ | $n$ | $P_3$ | $-t_h$ |
| Fall at $k$ | $m$ | $P_4$ | A root of $(Z-W)U^2-WSU-2W$ |
| Rise at $k$ | $n$ | $P_3$ | A root of $ZU^2-2W$ |

In the second row there is no trimming at $m/g$ by the choice of $p$. This same choice ensures $q\ge3$ and $q\ne p$ in all rows. We have
$$
\log p\le\log q<L/2,\qquad 0.96x<d\log q\le\log(2M)<2x. \tag{3}
$$

## 3. A local target of small height

Write $v_p(p)=1$ and extend this valuation to an algebraic closure of $\mathbb Q_p$. Choose the target from §2 so that $\eta=\xi/g$ satisfies
$$
v_p(q^d-\eta)\log p > c x,\qquad
c=\begin{cases}
0.45 & \text{fall in the pair},\\
0.90 & \text{either selected extreme at }k .
\end{cases} \tag{4}
$$
For the first row the difference is $X_h/g$, giving a lower bound greater than $0.46x-L/2>0.45x$.

For the other rows write $F$ for the polynomial in the table. If $p$ falls at $k$, reducing (2) modulo the full power of $p$ in $n$ gives $F(m)\equiv0$ in that modulus. If $p$ rises at $k$, reduce (2) modulo the full power of $p$ in $m$ to get $F(n)\equiv0$. Thus $v_p(F(T))\log p>0.96x$.

Write $F(U)=A(U-\xi_1)(U-\xi_2)$. Its discriminant is respectively $W(8Z+W)$ or $8ZW$, a positive integer at most $9Z^2$. Both roots are real algebraic numbers of degree at most two and we can view them in the chosen local algebraic closure. Their separation satisfies
$$
v_p(\xi_1-\xi_2)\log p
=\left(\tfrac12 v_p(\operatorname{disc} F)-v_p(A)\right)\log p
\le\log(3Z)<L .
$$
By the ultrametric inequality the smaller of the two valuations $v_p(T-\xi_s)$ is at most $v_p(\xi_1-\xi_2)$. As $1\le A\le Z$, the larger valuation times $\log p$ exceeds $0.96x-2L$. Taking this root for $\xi$ and dividing by $g$ costs at most another $L/2$. This gives (4).

Let $h$ denote absolute logarithmic height. In the first row $h(\xi)\le\log 2$. For both quadratics every complex root has modulus at most $1+3Z/A\le4Z/A$ by the elementary root bound. A rational root has numerator of absolute value at most $2Z$ and positive denominator at most $A$ in lowest terms. For an irrational root the leading coefficient of its primitive minimal polynomial is at most $A$, so
$$
h(\xi)\le\tfrac12\log\big(A(4Z/A)^2\big)\le L .
$$
In each case $h(\eta)\le h(\xi)+\log g\le 3L/2<2L$. Equation (3) therefore gives $\eta\ne\pm q^d$. Also $\eta$ is a $p$-adic unit by (4).

## 4. Multiplicatively dependent bases

If $q,\eta$ are multiplicatively dependent, then $\eta^r=q^s$ for some integers $r>0,s$. In degree $\delta=[\mathbb Q(\eta):\mathbb Q]\le2$, taking absolute norms shows that $|\operatorname{Norm}(\eta)|=q^{s\delta/r}$ is rational, hence $s\delta/r$ is an integer. As $\eta$ is real, $\eta^2=q^v$ for an integer $v$ with $|v|\log q=2h(\eta)<4L$.

By (3), $J=2d-v$ satisfies $0<J<5x$. Since $q^2\equiv1\bmod p$ and $q^2\equiv1\bmod8$ for $p=2$, lifting the exponent gives
$$
\begin{aligned}
v_p(q^d-\eta)\log p
&\le v_p(q^{2d}-\eta^2)\log p\\
&=v_p(q^J-1)\log p\\
&\le v_p(q^{2J}-1)\log p\\
&\le 2\log q+\log J<L+\log(5x)<0.45x.
\end{aligned}
$$
This contradicts (4).

## 5. Two independent logarithms

We use [Bugeaud and Laurent, Theorem 3 and Corollary 1, pp. 3–4](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4). In their normalization, let $z_1,z_2$ be multiplicatively independent algebraic $p$-adic units. Let $f$ be the residue degree of $\mathbb Q_p(z_1,z_2)$ over $\mathbb Q_p$, and $D=[\mathbb Q(z_1,z_2):\mathbb Q]/f$. For positive integers $b_1,b_2$ take $J_i=\log A_i\ge\max(h(z_i),\log p/D)$ with $J_i>0$ and put
$$
B'=\frac{b_1}{D J_2}+\frac{b_2}{D J_1}.
$$
Their corollary, multiplied by $\log p$, gives
$$
v_p(z_1^{b_1}-z_2^{b_2})\log p
\le
\frac{24p}{(\log p)^3}\frac{p^f-1}{p-1}D^4 J_1J_2
\max\{\log B'+\log\log p+0.4,\ 10\log p/D,\ 10\}^2. \tag{5}
$$
For $p=2,3$ the first factor is below 220 and the maximum is at most $\max\{\log B'+0.5,11\}$. In degree one the factor $D^4(p^f-1)/(p-1)$ is 1. In degree two it is 16 if $f=1$ and $p+1\le4$ if $f=2$.

Use $z_1=q,\ z_2=\eta,\ b_1=d,\ b_2=1,\ J_1=\log q,\ J_2=2L$. All height and local conditions follow from §§2–3. With $U=x/(L\log q)$, (3) gives
$$
B'\le d/(2L)+1/\log q<2U.
$$
By (4) and (5),
$$
 cU<440K\max\{\log(2U)+0.5,11\}^2,\qquad
 (c,K)=(0.45,1)\ \text{or}\ (0.90,16).
$$
At $U=2\cdot10^6$ the maximum is below $15.8$ and in each case $440K(15.8)^2<cU$. The right side divided by $U$ is decreasing, since the nonconstant branch of the maximum takes values greater than two when active. Hence $U<2\cdot10^6$. Using $\log q<L/2$ proves (1) for the extremes.

## 6. Retained rises and checks

For completeness suppose $p$ is a retained rise at $h=i$ or $j$. Write $r=v_p(X_h)$, so $p^r>M^{1/5}$ and $p^r\mid m-n$. Since $n\equiv-t_h\bmod p^r$, we have $v_p(n)=v_p(t_h)\le1$. By our choice of $p$ there is no trimming at $k$. Thus $m/g=P_4^{d_1},\ n/g=P_3^{d_2}$ with $P_3,P_4\ge p$ distinct from $p$. Both are prime. Therefore
$$
v_p(P_4^{d_1}-P_3^{d_2})\log p> x/5-\log2>0.19x.
$$
As in [PR 117, §5](../gap-nine/README.md), use (5) with $J_1=\log P_4,\ J_2=\log P_3$. With $U=x/(J_1J_2)$ we have $B'<4U$ from $d_iJ_i<2x$. Hence $0.19U<220\max\{\log(4U)+0.5,11\}^2$, which forces $U<10^6$ by the same comparison. Now $J_1+J_2<L/2$ gives $x<10^6L^2/16$.

The [arithmetic check](local.py) verifies the numerical margins by rational arithmetic with elementary bounds on exponentials. Its scope is the constants and the discriminant calculations. The local argument above requires mathematical review. From this directory use Python 3.9 or later with assertions enabled and compare with the [log](local.log).

~~~sh
python3 local.py | diff -u local.log -
~~~
