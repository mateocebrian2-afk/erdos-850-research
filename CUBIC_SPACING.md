# A height bound in terms of relative cubic excess

Mateo Cebrián Fraile · 22 December 2026 · Erdős #850 · Partial result for review

For positive starts $x<y$ put $X_i=x+i$, $Y_i=y+i$ for $0\le i\le2$. Assume only that $\operatorname{rad}(X_i)\mid Y_i$ for each $i$. A match below means this one-sided condition, allowing new primes in the larger triple. It follows from the equalities in #850 and is the reverse direction to the inclusion in Corollary 2 of the Hexagon paper linked below. Define the **relative cubic excess**

$$
V=\prod_i\frac{Y_i}{\gcd(Y_i,X_i^3)}.
$$

This is the product of the three denominators considered in [the previous note](CUBIC_GAP.md), with each fraction $X_i^3/Y_i$ reduced separately. We give bounds independent of the computer-assisted exclusion $V\le1000$ there. All logs are natural.

**Theorem.**

1. Always $y+1<6V(x+1)$. If $X_i\mid Y_i$ for at least one $i$, then $y<48V^2$, sharpened to **$y<7V^2$ for $V\ge256$**.
2. Without any divisibility assumption, let $M=\log(2V^{1/3})$, $H=\log(8V^2)$, and $P_r$ be the product of the first $r$ primes, with $P_0=1$. Put

$$
C=2H\max_{P_r^3<8V}30^{r+4}(r+1)^5 (M/r)^r,\qquad T=C+4,
$$

where the last factor is 1 at $r=0$. Then

$$
\log(y+1)<\log(6V)+2T\log(20T).
$$

The right side grows as $V^{o(1)}$. In particular, for every fixed $a>0$, any match at sufficiently large $y$ must have $V>(\log y)^a$. Section 4 gives a more precise rate.

The estimates have an infinite domain even if #850 has no counterexample. For every $x$ take $y=x+t\operatorname{rad}(x(x+1)(x+2))$ for any positive integer $t$. The unrestricted equality problem remains open. This is a relative estimate. It does not impose an absolute upper bound on $V$ or assume the [fixed-parameter comparison of Hexagon 2612.05329](https://hexagonmath.org/pdf/2612.05329v1).

## 1. A denominator for the normalized gap

Write $D=y-x$, $\epsilon=\gcd(x,2)$, $g_i=\gcd(X_i,Y_i)$, $b_i=X_i/g_i$, $G=g_0g_1g_2$. Consecutive $g_i$ are coprime. The endpoints have gcd $\epsilon$ since an even lower entry must remain even, forcing equal parities of $x,y$. Thus $G/\epsilon$ is their lcm and divides $D$. Set $K=\epsilon D/G$.

Reduce $Y_i/g_i^3=A_i/W_i$ to lowest terms. Then $A_i=Y_i/\gcd(Y_i,X_i^3)$ by comparing valuations, and $W=\prod_iW_i$ satisfies

$$
\frac{D^3}{Y_0Y_1Y_2}=\frac{K^3 W}{\epsilon^3 V}<1.
$$

In fact $\epsilon^2\mid W$. For even starts one upper endpoint has valuation 1 at 2, and its $g_i$ also has valuation 1. Its $W_i$ therefore contains a factor 4. Consequently $\Delta=\epsilon V-K^3 W/\epsilon^2$ is a positive integer. With $n=y+1$, $m=x+1$, we have

$$
\frac{1}{\epsilon V}\le \frac{\Delta}{\epsilon V}
=1-\frac{D^3}{n^3-n}<1-(1-m/n)^3<3m/n.
$$

This proves the first inequality and in particular $y/x<6V(1+1/x)$.

## 2. One divisibility already controls the height

If $p\mid b_i$, write $u=v_p(X_i)>v_p(Y_i)=v\ge1$ by the assumed inclusion. Then $v_p(W_i)=2v$. Hence $\operatorname{rad}(b_i)^2\mid W_i$. No prime can divide two different $b_i$. Only 2 could occur twice, and one lower even endpoint has valuation 1, which cannot decrease.

If $b_i=1$ then $X_i^3=Y_i W_i/A_i$, giving

$$
x^2\le X_i^2\le (y/x)W_i<6VW_i(1+1/x).
$$

We use the elementary implication $x^2<c^2(1+1/x)\Rightarrow x<c+1/2$ because $x^3/(x+1)>(x-1/2)^2$ for $x\ge1$.

Since $W_i\le W<8V$, we have $x<\sqrt{48}V+1/2$, hence $x\le7V$ by integrality. Now $y+1<6V(7V+1)\le48V^2$.

For $V\ge256$, we can choose a position with $b_i=1$ and $W_i<8V/36$. Indeed, if it is the only one, the other two $W_j$ together contain the squares of two distinct primes. Otherwise the smaller of two such $W_i$ is below $\sqrt{8V}\le8V/36$. Therefore

$$
x<\frac{2}{\sqrt3}V+\frac12,\qquad
y+1<6V\left(\frac{2}{\sqrt3}V+\frac32\right)<7V^2,
$$

using $2/\sqrt3<1.155$ and $V\ge256$.

**Numerical implications for equal prime sets only, separate from the proof.** For the original #850 hypothesis, with [our earlier scan](PARTNER_HEIGHT_SCAN.md) giving $y>10^{12}$, one divisibility forces $V\ge377965$. If one uses [GeoYWang's reported scan](https://github.com/GeoYWang/erdos-850-458) through $10^{18}$, the threshold becomes $377964474$. Wang describes the computation as uncertified. We have not rerun it. Both conclusions first rule out $V<256$ with $48V^2$.

## 3. A pair with few decreasing primes

Let $L_i=\operatorname{rad}(b_i)$ with $\operatorname{rad}(1)=1$. By section 2,

$$
(L_0L_1L_2)^2\mid W,\qquad
\min_{i<j} L_iL_j\le (L_0L_1L_2)^{2/3}\le W^{1/3}<2V^{1/3}/K.
$$

Choose a minimizing pair $i<j$ and let $r$ count the primes dividing $b_i b_j$. Thus $(KP_r)^3<8V$. Set $T_i=Y_i/X_i^3$ and similarly for $j$. The function $(z+D)/z^3$ is strictly decreasing. Since $Y_j>Y_i$,

$$
0<1-T_j/T_i<1-(1+2/x)^{-3}<6/x.
$$

The last inequality follows from the tangent at zero of $(1+t)^{-3}$. Now

$$
T_j/T_i=\gamma (b_i/b_j)^3,\qquad
\gamma=\frac{A_jW_i}{A_iW_j}.
$$

Use **one rational factor** for $\gamma$ and expand only $b_i/b_j$ into primes. The logarithmic height of $\gamma$ is at most $H$, as both numerator and denominator are at most $VW<8V^2$. Omit $\gamma$ if it equals 1. By strict spacing at least one factor remains.

We use Matveev's real-field estimate in the form of [Theorem 2, INTEGERS 13 (2013), A33](https://math.colgate.edu/~integers/n33/n33.pdf#page=3), in degree one. For positive rationals $z_l$ with nonzero integer exponents $e_l$, if $\Lambda=\prod_{l=1}^t z_l^{e_l}-1\ne0$, then

$$
-\log|\Lambda|<1.4\cdot30^{t+3}t^{4.5}(1+\log B)\prod_{l=1}^t H_l,
$$

where $B\ge\max_l |e_l|$ and $H_l\ge\max(h(z_l),|\log z_l|,0.16)$. Here $h(a/b)=\log\max(a,b)$ in positive reduced terms.

Take $X=\log(x+2)>1$, $B=5X$, since each prime exponent has absolute value at most $3X/\log2$. We can use $H$ for the rational and $\log p$ for each prime. The prime heights have sum at most $M$, so their product is at most $(M/r)^r$ by arithmetic-geometric mean, with empty product 1. Since $H>1$ and $t\le r+1$, this gives

$$
\log(x/6)<-\log|T_j/T_i-1|< C(1+\log(5X)).
$$

As $x+2\le3x$, we get $X<\log18+C\log(5eX)<T\log(20X)$. The function $u/\log(20u)$ increases for $u\ge1$. At $u=2T\log(20T)$ it exceeds $T$ because $2\log(20T)<20T$. Thus $X<2T\log(20T)$. Section 1 completes the proof.

## 4. Growth of the explicit bound

As $V$ tends to infinity, $P_r\ge(r+1)!$ gives $r\le(1+o(1))M/\log M$ uniformly in the maximum. The function $r\log(M/r)$ is increasing up to $M/e$. Evaluating at the preceding upper bound therefore gives

$$
\log C\le (1+o(1))\frac{M\log\log M}{\log M}.
$$

The factors outside $(M/r)^r$ contribute $O(r+\log M)$ to the logarithm. Taking a log of the upper bound in part 2 of the theorem adds at most $O(\log M)$ to $\log C$. Hence

$$
\log\log(y+1)\le (1/3+o(1))\frac{\log V\,\log\log\log V}{\log\log V}.
$$

Equivalently, writing $s=\log\log(y+1)$, for every $\eta>0$ and all sufficiently large $y$, any match satisfies

$$
\log V\ge(3-\eta)\frac{s\log s}{\log\log s}.
$$

Indeed $V$ must tend to infinity if $y$ does, by the explicit bound. The function $u\log\log u/\log u$ is eventually increasing, and substitution of $u=(3-\eta)s\log s/\log\log s$ for $0<\eta<3$ in the preceding upper estimate would give at most $(1-\eta/3+o(1))s$. This is a necessary condition, with no assertion that matches exist at any height.

## Reproduction and scope

Run **python3 cubic_spacing.py** with assertions enabled. The [calculator](cubic_spacing.py) rounds up using integer bit lengths for natural logarithms and uses $(8V)$ inside the log for $3M$. The optional lower bound on $K$ only narrows the allowed primorials. See [output](cubic_spacing.log). The tests exercise the identities on same-parity pairs and the valuation bound on matched single coordinates. A second family tests all three positions with one-sided inclusion, including cases with no divisibilities. They cannot certify the proof. Even $V\le10^6$ gives only $\log(y+1)<3.86\cdot10^{18}$ with this rounding, far beyond direct search.

This develops the [cubic-ratio approach](CUBIC_RATIO.md) of Luis Cebrian Fraile and the [relative product argument](CUBIC_GAP.md). Mathematical derivation, writing and code by OpenAI ChatGPT (GPT-6, Codex) at Mateo Cebrián Fraile's request. No claim of human peer review or priority.
