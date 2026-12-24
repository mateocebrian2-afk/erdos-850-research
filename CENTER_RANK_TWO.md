# Effective finiteness for odd centers of multiplicative rank two

Mateo Cebrián Fraile · 24 December 2026 · Erdős #850 · Proposed proof for independent review

Let $1\le x<y$ have matching sets of prime divisors at offsets $0,1,2$. Write
$$
 m=x+1,\qquad n=y+1,\qquad K=\frac{2(n-m)}{m^2-1}.
$$
Assume $m$ is odd, so $n$ is odd too. For now $K$ is a positive **rational** number. Rank means the dimension over $\mathbb Q$ of the span of the prime valuation vectors of $m,n,K$.

**Proposed theorem.** There are only effectively finitely many such matches for which $m,n,K$ are multiplicatively dependent. More explicitly, with natural logs,
$$
 \boxed{\log\log n<10^{18}.}
$$
This is an impractical upper bound, not an exclusion. The proof uses classical linear forms in logarithms, with no cubic abc inequality, spectral input or computational exclusion. It covers arbitrarily many prime factors and both possibilities for $m\mid n$. It makes no claim for even centers or multiplicative rank three.

**What this adds.** For odd centers the rank condition itself forces endpoint divisibility. It groups the primes into two coprime, possibly composite bases. In the loss case this extends the setting of [PR 30](FINITE_LOSS.md). In the gain case the argument of [PR 25](TWO_ODD_POWERS.md) used a single sign for a square root modulo a prime power, which need not persist for a composite modulus. A second logarithmic comparison here handles the potentially very large ratio $\log n/\log m$. The new proof does not require the separate [PR 33](https://github.com/mateocebrian2-afk/erdos-850-research/pull/33) to be merged.

## 1. Why there are exactly two groups

First $m,n$ are multiplicatively independent. Otherwise $m=L^r,n=L^s$ for an odd integer $L>1$ and $0<r<s$. A primitive divisor of $L^{2s}-1$ by [Zsigmondy's theorem](https://bartmichels.github.io/files/zsigmondy_en.pdf) cannot divide $L^{2r}-1$, contrary to endpoint matching. The exponent is at least 4 and the base is odd, avoiding both exceptions.

Thus under the hypothesis the valuation vector of $K$ lies in the span of those of $m,n$. It vanishes off the support of $m$. At every prime of $m$ the denominator $m^2-1$ is a unit and the prime is odd, so $K$ has positive valuation there. Consequently $K$ is an odd integer. As $\operatorname{lcm}(m-1,m+1)=(m^2-1)/2$, both endpoints divide their partners.

Use rows $(\nu_p(m),\nu_p(n/m),\nu_p(K/m))$. They lie in a plane through zero. A growing prime gives $(a,T,0)$ up to positive scaling with $a,T>0$, and one exists since $n>m$. A falling prime gives $(d,-R,-R)$ with $d>R>0$. An unchanged prime gives $(d,0,R)$ with $d>0,R\ge0$. This follows by comparing the valuations of $n-m$.

There must be a row with nonzero last entry. Otherwise $K=m$, so $n/m=(m^2+1)/2>1$ is coprime to $m$, impossible. Choose one such row and the growing row.

* With a falling row the plane satisfies $x_1=(a/T)x_2-(d/R+a/T)x_3$. No unchanged row can lie in it.
* With an unchanged row with $R>0$ the plane satisfies $x_1=(a/T)x_2+(d/R)x_3$. No falling row can lie in it.

Each plane fixes the proportions within each type. Normalize so $\gcd(a,T)=\gcd(d,R)=1$. Every row is an integer multiple of one of the two primitive rows. Taking products of prime powers with these multiples as exponents gives coprime odd integers $A,B\ge3$. Set $Z=A^T$, $Q=B^R$. In both cases $m=A^aB^d$.

| Case | $K$ | $n$ | Equation |
|---|---|---|---|
| Loss ($d>R$) | $m/Q$ | $KZ$ | $2Z=m^2+2Q-1$ |
| Gain ($d>0$) | $mQ$ | $mZ$ | $2Z=Qm^2+2-Q$ |

Conversely these two forms force rank at most two. In particular having just two distinct prime factors in odd integral $K$ suffices for the rank condition, since every prime of $m$ divides $K$. With three or more primes, equal row proportions within each group matter. The prime count alone does not force the condition.

In both equations $T>2a$ because $Z>A^{2a}$. Put
$$
 h=\gcd(T,R),\quad M=T\max(R,d)/h,\quad H=\log n,\quad L=\log m.
$$
We have $M\ge\max(T,R,d)\ge3$, $T\log A\le H$ and $\max(R,d)\log B\le H$ (in gain $Q<Z$). In particular $H\ge\sqrt M$.

## 2. Restricting the primes with excess valuation

The positive coprime quotients
$$
 C_\epsilon=\frac{n-\epsilon}{m-\epsilon}=1+K(m+\epsilon)/2,\qquad \epsilon=\pm1
$$
differ by $K$ and are 1 modulo $K$. Write $D_\epsilon$ for the odd part of $\gcd(C_\epsilon,m-\epsilon)$ and $D=D_1D_{-1}$. Modulo $D_\epsilon$ we have $m\equiv n\equiv\epsilon$ and $K\equiv-\epsilon$. Thus $A^{2T}\equiv B^{2R}\equiv m^2\equiv1\bmod D$.

For an odd prime $\ell\mid C_\epsilon/D_\epsilon$, let $e=\nu_\ell(m-\epsilon)\ge1$ by support matching. Modulo $\ell^{e+1}$ put $u=\epsilon m-1$. Then $u^2\equiv0$, $n\equiv\epsilon$, and $K\equiv-\epsilon(1-u/2)$. This gives the following expansions.

| Case | $Z$ | $Q$ |
|---|---|---|
| Loss | $-(1+u/2)$ | $-(1+3u/2)$ |
| Gain | $1-u$ | $-(1-3u/2)$ |

Use $m^{TR/h}=Z^{aR/h}Q^{dT/h}$. The signs on the two sides already agree modulo $\ell$, hence agree as integers. Comparing the linear terms gives $Wu/2\equiv0$ up to sign, where
$$
 W=\begin{cases}
 (aR+3dT-2TR)/h &\text{in loss},\\
 (2TR+2aR+3dT)/h &\text{in gain}.
 \end{cases}
$$
Thus $\ell\mid W$. In loss $d>R$, and in both cases $2a<T$, so $0<W\le7M$. Keeping 2 separately avoids needing a bound on its valuation. Consequently
$$
 \frac{C_1}{C_{-1}}=\frac{D_1}{D_{-1}}\prod_{p\in S}p^{b_p},
 \qquad \prod_{p\in S}p\le 2W\le14M,\qquad 0<|b_p|\le 2H. \tag{1}
$$
Here $S$ comprises the primes in the two excess quotients. Coprimality prevents cancellation.

## 3. Bounding the common divisors

We have $D\le m^2-1$. We also claim
$$
 \log D\le 4H/\sqrt M. \tag{2}
$$
For $D>1$ the subgroup generated by $A^2,B^2$ modulo $D$ is an image of $(\mathbb Z/T)\times(\mathbb Z/R)$ with $(a,d)$ in the kernel. This element has order $\operatorname{lcm}(T,R)$, giving image size at most $h$. Write $U=\log A,V=\log B$. Among
$$
 A^{2i}B^{2j},\quad 0\le i\le\lfloor\sqrt{hV/U}\rfloor,\quad
 0\le j\le\lfloor\sqrt{hU/V}\rfloor
$$
there are more than $h$ distinct integers since $A,B$ are coprime. Two agree modulo $D$. Their nonzero difference has absolute value below $\exp(4\sqrt{hUV})$. Section 1 gives (2).

## 4. A polynomial bound in the exponents

We need $H\le M^{30}$ so that the logarithm of the exponent bound in Matveev's theorem stays small. Here are details adapting the [Runge construction of PR 28](PAIRED_ROOTS.md). In gain the lower power $R$ can be close to the leading degree, and the perturbation has the opposite sign.

Write $c=2a$, $s=T-c\ge1$. In loss take $v=2d$, $G(Y)=2Y^R-1$. In gain take $v=2d+R$, $G(Y)=2-Y^R$. In either case $R<v\le3M$, and
$$
 f(X,Y)=X^c(2X^s-Y^v)-G(Y),\qquad f(A,B)=0.
$$
This polynomial is irreducible over $\mathbb Q$. Give $X,Y$ weights $v/s,1$. The top binomial is irreducible by Eisenstein at 2 in $Y$ over $\mathbb Z[X]$. Thus a nontrivial factorization would have a nonconstant factor with top form a constant times $X^j$, $j>0$. Its leading coefficient in $X$ is constant. Scaling $X=Y^{v/s}z$ and dividing by $Y^{jv/s}$ gives a limit proportional to $z^j$. All its roots satisfy $X=o(Y^{v/s})$ as real $Y\to+\infty$. The equation then forces $|X|^c=O(Y^{R-v})$. Its constant coefficient is a polynomial tending to zero, impossible since $f(0,Y)=-G(Y)\ne0$ as a polynomial. Primitivity gives irreducibility over $\mathbb Q(Y)$ too.

Suppose $\log B>M^{24}$. Put
$$
 \xi=(Y^v/2)^{1/s},\quad u=G(Y)/(Y^v\xi^c),\quad
 \lambda=v-R+cv/s\ge1.
$$
On the branch $X=\xi(1+w)^{1/s}$ we have $w(1+w)^{c/s}=u$. For $0\le j<T$, Lagrange inversion yields
$$
 X^j=\xi^j\sum_{k\ge0}b_{jk}u^k,\quad b_{j0}=1,\quad
 b_{jk}=\frac j{sk}\binom{(j-ck)/s-1}{k-1}\quad(k\ge1).
$$
The numerator product after clearing $s^k k!$ has $k$ factors bounded by $3Mk$. Thus $|b_{jk}|\le(10M)^k$. Also $s^{2k}b_{jk}$ is integral. At primes dividing $s$ use $\nu_p(k!)\le k$. At other primes write $b_{jk}$ as $\binom{z}{k}+(c/s)\binom{z-1}{k-1}$ with $z=(j-ck)/s$, and approximate $z$ by nonnegative integers in the $p$-adic integers. At $Y=B$, $|u|\le3\cdot 2^M B^{-\lambda}$ and the series converges. It gives the actual positive solution $A$ since $|2A^s/B^v-1|\le3/B$ and the map $w\mapsto w(1+w)^{c/s}$ is strictly increasing for $|w|<1/(2M)$. The local inverse stays there by the series (or by the values at the two ends of this interval).

Let $P=2T^2v+2T\le M^5$. Use the $N$ monomials $X^jY^l$ with $0\le j<T$, $l\ge0$, $l+jv/s\le P$. Then
$$
 N-s(P+1)=c(P+1)-\sum_{j<T}\lceil jv/s\rceil>0,\qquad N\le M^7.
$$
Indeed the sum is at most $T^2v+T$. For $j-ck=sq+\rho$, $0\le\rho<s$, the index $k$ contributes
$$
 b_{jk}2^{-q}\xi^\rho Y^{l-vk+vq}G(Y)^k.
$$
After expansion all weights are at most $P-k\lambda$. For each $\rho$ cancel the coefficients of $\xi^\rho Y^b$ of weight between 0 and $P$, including negative integers $b$ when appropriate. This gives at most $s(P+1)$ rational equations involving $k\le P$.

Multiplying by $2^M s^{2P}$ gives an integral matrix since $-Mk\le q\le M$. Its entries have absolute value at most
$$
 2^M s^{2P}(P+1)(30M\,2^M)^P<\exp(M^9).
$$
Using maximal nonsingular minors with one extra column (or a unit vector at rank zero) gives a nonzero integral kernel polynomial $J$ with coefficients of absolute value below $\exp(M^{18})$ by the determinant bound $N!\exp(NM^9)$.

All uncancelled weights through $P$ are at most $-1/s$. For $k=P+1+i$ they are at most $-1-i$. Put $B_0=30M\,2^M$. Since $B>2B_0$, the geometric tail gives
$$
 |J(A,B)|\le N\exp(M^{18}) B^{-1/s}(P+3)B_0^{P+1}<1.
$$
Thus $J(A,B)=0$. As $\deg_X J<T$, the resultant in $X$ is a nonzero integral polynomial in $Y$. By the Sylvester determinant its coefficient 1-norm is at most
$$
 (2T)!\,6^T\big(N\exp(M^{18})\big)^T<\exp(M^{22}).
$$
The root bound contradicts $\log B>M^{24}$. Finally $2A^T\le2A^cB^v$ gives $s\log A\le v\log B$. Since $n\le A^{a+T}B^d$, we obtain $H\le M^{30}$.

## 5. Two comparisons with the same prime set

Put $u=\log M\ge1$ and
$$
 F=10^9(10u)^6\prod_{p\in S}(30\log p).
$$
For a positive rational $r$ of logarithmic height at most $J_0\ge1$, and exponents $\pm b_p$ as in (1), a nonzero $\Lambda=r\prod p^{\pm b_p}-1$ satisfies
$$
 -\log|\Lambda|< F J_0.
$$
This is [Matveev's estimate as stated by Luca and Oyono, INTEGERS 13 (2013), A33, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3), with degree 1, omitting $r$ when it is 1. There are at most $1+\log(14M)/\log2\le10u$ factors. The exponent bound is $2H$ and $1+\log(2H)\le32u$ by Section 4. The prefactor $1.4\cdot30^4(10u)^{4.5}(32u)$ is below $10^9(10u)^6$. No independence assumption on the rational numbers is needed.

Apply this twice.

1. For $C_1/C_{-1}-1=K/C_{-1}<3/m$ take $r=D_1/D_{-1}$ and $J_0=4H/\sqrt M$ by (2). Hence $L\le6FH/\sqrt M$.
2. For $(n+1)/(n-1)-1=2/(n-1)<3/n$ use the **inverse** of (1) multiplied by $(m+1)/(m-1)$. Now $r=(m+1)D_{-1}/((m-1)D_1)$ has height at most $3L$ since $D_\epsilon\le m+1$ and $(m+1)^2\le m^3$. Thus $H\le4FL$.

Both forms are positive. Combining them eliminates both heights:
$$
 \sqrt M\le24F^2. \tag{3}
$$
This second comparison is important when $K=mQ$ with $Q$ very large. The first comparison alone does not bound $H/L$.

For $t\ge30$ one has $\log(30t)\le(6/25)t$ by checking 30 and differentiating. For primes below $e^{30}<2\cdot10^{13}$ use $\log(30\log p)<7$. Thus
$$
 \log\prod_{p\in S}(30\log p)\le 1.4\cdot10^{14}+\tfrac6{25}\log(14M).
$$
Taking logs in (3) gives
$$
 u/50<3\cdot10^{14}+100+12\log u.
$$
This fails at $u=2\cdot10^{16}$ and the difference of the two sides increases thereafter. Hence $\log H\le30u<10^{18}$, as claimed.

## 6. Review and remaining gap

Run **python3 center_rank_checks.py** with Python 3.9 or later and compare with the [log](center_rank_checks.log). The [checks](center_rank_checks.py) test the two planes, both first-order expansions, scaled Lagrange coefficients including the sign-independent series identities, and some cutoff arithmetic. These finite controls do not establish the theorem. The proof above carries the full ranges.

For loss, the cubic obstruction in [PR 33](https://github.com/mateocebrian2-afk/erdos-850-research/pull/33) also extends to the two composite bases here. Its parity argument uses prime divisors of $A$ to infer $A\ge7$ since $2Q\equiv1$ at each such divisor and $Q$ is a square. Its distinctness argument needs only coprimality, and $\operatorname{rad}(K)\le AB$ still holds. Its finite check involves exponents only. The resulting **exclusion** still requires the separate cubic inequality. No gain exclusion for arbitrary composite bases follows from this observation.

For example, one increasing prime and two decreasing primes with different ratios of valuation changes to initial valuations give rank three. The two-group argument does not apply there. The bound proved here does not settle existence even in rank two.
