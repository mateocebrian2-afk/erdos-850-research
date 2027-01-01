# A triangular interpolation test for individual pairs

This note supplies the two hypotheses named hbu and hskip in
[Candidates80.lean](Candidates80.lean). It is a paper proof with a
finite rational computation. Lean checks the input bounds and the
subsequent list theorems. The passage from the input bounds to hbu and
hskip has yet to be verified in Lean.

Use the [family, prime cutoff and scope80](README_ETAPA80.md) of this
stage. Then

$$
 bu\le1110,\qquad
 (b,u)\notin\{(84,13),(72,15),(48,23),(30,37),(24,45),(18,61)\}.
$$

In particular $u\le185$. The proof starts with the 2554 pairs allowed
by $6\mid b$, $6\le b\le324$, odd $3\le u\le1139$ and $bu\le6834$
from [outer80](Outer80.lean). It does not take the previous paper
list of 628 pairs as an input.

## Interpolation

The construction is from sections 1 and 4 of the
[stage 78 proof](../stage78/BIVARIATE.md). We give the estimates here
to identify every inequality used in [screen80.py](screen80.py).

Put $P=\log p$, $w=t\log 3/P$, $D=d/b$ and $A_0=D/u$. We have
$d>(u+2)b$ and $d<p$ by the archived reduction and stage 79. In
particular $A_0>1$. Take $X,Z,R$ from [root80](Root80.lean), so

$$
 X,|Z|>p^b,\quad R\equiv1\pmod {p^b},\qquad
 R^2\equiv X,\quad R^u Z\equiv1\pmod {p^d},
$$

and $u\log X\le dP$, $2\log|Z|\le wP$. Choose $\lambda>0$ with
$\lambda w\le bu$, and $0<H<1$ with $Hu\ge1$. Define

$$
 s=\frac{u^2}{2\lambda D},\quad m=\left\lfloor\frac{Hu-1}{s}\right\rfloor,
 \quad r_j=1+\lfloor Hu-sj\rfloor,\quad K=um+2(r_0-1).
$$

For $0\le j\le m$ take nodes $k=2i+u(m-j)$ with $0\le i<r_j$.
Since $2\le r_j\le u$ and $u$ is odd, $k$ modulo $u$ determines $i$,
and all nodes are distinct. Write $E$ for the nodes retained after the
deletions below, $N=|E|-1$ and $A=[0,K]\cap\mathbb Z\setminus E$.
With

$$
 c_k=(-1)^{K-k}\binom Kk\prod_{h\in A}(k-h)
     =\frac{K!}{\prod_{h\in E,\ h\ne k}(k-h)},
$$

the sign is the parity sign of the number of retained nodes above $k$.
Keep the top node $k_j$ in each row. These decrease with successive
gaps at least $u$. For $j=1,\ldots,m$ delete $k_{j-1}-2$ if necessary
to make $c_{k_j}Z^j>0$. This node lies strictly between $k_j$ and
$k_{j-1}$, so earlier choices remain unchanged.

Let $C$ be any positive common divisor of the coefficients, including
the option $C=1$. The polynomial $Q(z)=\sum_{k\in E}(c_k/C)z^k$
has a zero of order at least $N$ at 1. Indeed, for $i<N$ the
coefficient of $(z-1)^i$ before division is the $K$th forward difference
of a polynomial of degree at most $i+K-N<K$. The coefficients still
vanish after division. This is the principle proved in
[Moments79](../stage79/Moments79.lean). In particular $C$ may share
factors with $p$. Set

$$
 F=\sum_{k\in E}(c_k/C)X^i Z^j,\qquad R^{um}F\equiv Q(R)\pmod {p^d}.
$$

Thus $N\ge D$ gives $p^d\mid F$. For $K<d$, consecutive retained
nodes in a row have gap $h=2$ or $4$. The ratio of magnitudes of
the earlier term to the later term is at most $K^h/X^{h/2}<1/2$ by
[ratioSharp80](Ratio80.lean) and $X>p^b>d^6$. The last term
dominates the others in the row by geometric summation. The signs
chosen above give $F>0$. Also

$$
 i\log_p X+j\log_p|Z|
 \le (Hu-sj)d/u+jbu/(2\lambda)=Hd.
$$

It therefore suffices to show $\log(\sum |c_k|/C)<(1-H)dP$.

## Bounds used in the test

Choose $\varepsilon\ge1/A_0$ and put

$$
 k_*=2H(\lambda+\varepsilon),\qquad
 n_*=\lambda H^2+2\lambda H/u+\varepsilon(1+1/u),\qquad
 x_*=k_*-1.
$$

Then

$$
 K/D\le k_*,\qquad \lambda(H^2-H/u)\le N/D\le n_*.
$$

For the first inequality use $m\le Hu/s$. At most $m$ deletions
give $N\ge\sum_{j=0}^m\lfloor Hu-sj\rfloor$. For each
$i=1,\ldots,\lfloor Hu\rfloor$ at least $(Hu-i)/s$ rows reach
level $i$. The sum of these lower bounds is at least $Hu(Hu-1)/(2s)$.
The upper bound follows by summing $1+Hu-sj$ and bounding the
linear part by $Hu+(Hu)^2/(2s)$.

The program requires $1<k_*<b$ and $\lambda(H^2-H/u)>1$.
These give $K<d$ and $N>D$. If a node has rank $i$ in increasing
order from zero, its absolute denominator in the factorial expression
is at least $i!(N-i)!$. Thus

$$
 \sum |c_k|\le2^N K!/N!\le
 2^N ((K+N+1)/2)^{K-N}\le2^N K^{K-N}.
$$

The middle inequality is arithmetic-geometric mean, with an empty
product interpreted as 1. Since $K\ge2$ and $N>D$, replacing $N$
by $D$ in the last logarithmic estimate gives the simple cost per $D$

$$
 J_1=0.694+x_*\log K.
$$

### Removing common factors

For the second test consider omissions **before** the sign deletions.
For each $0\le i<u$, the nodes $2i+u(m-j)$ in $[0,K]$ correspond
to consecutive integer $j$. Within $[0,m]$ the retained ones form
an initial interval, possibly empty. Since $K<u(m+2)$, only $j=-1$
can contribute an earlier missing node. Any possible $j=m+1$ extends
the missing tail or forms a singleton. After allowing for the sign
deletions, all but at most $u+m$ omissions therefore form at most
$u$ disjoint progressions of step $u$.

For a progression of length $l$, the product of its differences from
any retained node is divisible by the part of $l!$ coprime to $u$.
Each block of $\ell^a$ differences for a prime $\ell\nmid u$ contains
a multiple of $\ell^a$. The factorial valuation formula gives a divisor
at least $l!/L(u)^l$, where

$$
 L(u)=\prod_{\ell\mid u,\ \ell\ \mathrm{prime}}\ell^{1/(\ell-1)}.
$$

Multiply these common divisors over the progressions. If their total
length is $S$, the resulting $C$ is at least $(S/(euL(u)))^S$ by
$l!\ge(l/e)^l$ and convexity of $l\log l$. Use the value 1 for $S=0$.
Put

$$
 B_*=(k_*+n_*+\varepsilon/u)/2,\qquad
 E_*=2\lambda H/u+\varepsilon.
$$

Then $(K+N+1)/2\le B_*D$, $K-N-S\le E_*D$ and $S/D\le x_*$.
Charge the exceptions at $\log K<35$, using
$K<d<690000000000000<2^{50}$. For the progression part put $z=S/D$.
The function $z\log(e B_*uL(u)/z)$ increases up to $x_*$ because
the program checks $B_*u\ge x_*$. This gives the normalized cost per $D$

$$
 J_2=0.694n_*+x_*\big(1+\log(B_*u/x_*)+\log L(u)\big)+35E_*.
$$

Either upper bound $J$ works if $H+J/(bP_{\min})<1$ for
$P\ge P_{\min}$. This proves $0<F<p^d$, the required contradiction.

## Finite computation

Take the smallest millionth $H$ satisfying the strict lower bound on
$N/D$. A failure to find usable parameters always keeps the pair.
For $A_0\le10000$ take $\varepsilon=1$ and
$\lambda=\min(bu/w_{\max},5/2)$. Here $d\le10000bu$, so
$w_{\max}=450$ if $bu\le1674$ and $784$ otherwise. These follow from
[limits80](Caps80.lean) and [smallDegree80](Outer80.lean), respectively.
Use $J_1$ with $K\le k_*10000u$ and $P_{\min}=34.5$.

For $A_0>10000$ take $\varepsilon=1/10000$ and
$\lambda=bu/w_{\max}$, using the smallest available upper bound from
[limits80](Caps80.lean) and [finer80](Finer80.lean). The quantity
$t/w=P/\log 3$ exceeds 31. Split it at 100 and 1000. With $v$ the
lower endpoint, use $P_{\min}=\max(34.5,1.098v)$. Try $J_1$ with
$\log K<35$ or $J_2$. Each discarded pair has a successful test in
all four cases.

| Case | Largest certified upper bound, rounded up | Pair attaining it | Test |
|---|---:|---|---|
| $A_0\le10000$ | 0.9476788 | (6,281) | Simple |
| $31\le t/w<100$ in the deep range | 0.9971770 | (228,5) | Normalized |
| $100\le t/w<1000$ in the deep range | 0.9976375 | (72,15) | Normalized |
| $1000\le t/w$ in the deep range | 0.9985683 | (6,187) | Normalized |

Run `python3 screen80.py` with assertions enabled. All arithmetic
comparisons use integers and fractions. For $1\le x\le2$ and
$z=(x-1)/(x+1)$ the code uses 13 terms of $2\operatorname{atanh}(z)$,
with tail bounded above by $2z^{27}/(27(1-z^2))$. It reduces larger
arguments by powers of two and rounds upper bounds upwards.

The code asserts equality of the surviving set with the 364 pairs
specified above and in [Candidates80.lean](Candidates80.lean).
Compared with the [stage 78 lists](../stage78/BIVARIATE.md), the counts
decrease by 264 pairs and 11847 triples. The largest remaining k is 92.
The two CSVs can be regenerated with `--pairs` and `--triples`.
