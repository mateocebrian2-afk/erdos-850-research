# Screening the multiplier for all odd exponents

**Status.** This is a mathematical proof with an exact rational
computation. The Lean files prove the change of variables, the
translation lemma, the integer moment identity, the cubic reduction
and the list counts. The application to variable numbers of columns
and the general coefficient bound below still require formalization.

Under the [stage 81 hypotheses](README_ETAPA81.md), including scope80,
we obtain the following necessary conditions on the inverse branch.

$$
 b\le210,\qquad u\le183,\qquad k\le35,\qquad buk\le1098.
$$

There are 306 pairs and 652 triples in the resulting lists. The test
starts with [outer80](../stage80/Outer80.lean). It does not need
the paper reduction in stage 80.

## 1. Data for the interpolation

Write $P=\log p$, $w=t\log 3/P$, $D=d/b$ and $A_0=D/u$.
The earlier reduction gives $d>(u+2)b$, so $A_0>1$.
For a positive integer $k$ use signed integers $x,z,R$ with

$$
 \gcd(s,u)=1,\quad 0<s<u,\quad R\equiv1\pmod {p^b},\qquad
 R^s\equiv x,\quad R^u z\equiv1\pmod {p^d},
$$

$$
 |x|,|z|>p^b,\quad u\log|x|\le dP,\quad
 2k\log|z|\le wP,\qquad 2bk<w.
$$

There are two applications.

* For the first pass, set the **test parameter** $k=1$ and $s=2$,
  using [root80](../stage80/Root80.lean). The true quotient may be
  larger. The strict lower bound $2b<w$ follows from
  [quotient79](../stage79/Main79.lean).
* For the second pass take the actual $k=(t-u)/\gcd(t-u,p-1)$.
  Then $\gcd(k,u)=1$, $s=2k\bmod u$ and the data follow from
  [fold81](Fold81.lean), [bezout81](Bezout81.lean) and quotient79.

## 2. Selecting nonvanishing data

Take a positive $\lambda\le buk/w$, $1\le n\le u$ and $0<H<1$.
For $i=0,\ldots,n-1$ with $i/u\le H$ put

$$
 m_i=\left\lfloor\frac{2\lambda D}{u}(H-i/u)\right\rfloor,
 \quad m=m_0,\quad K=um+s(n-1).
$$

Omit columns with $i/u>H$. In each remaining column take $0\le j\le m_i$,
with nodes and values

$$
 a=si+u(m-j),\qquad f(a)=x^i z^j .
$$

All nodes lie in $[0,K]$. The residue modulo $u$ determines $i$ and
then the index determines $j$. For every node,

$$
 R^{um}f(a)\equiv R^a\pmod {p^d},\qquad
 \log|f(a)|\le (i/u)dP+jwP/(2k)\le HdP .
$$

Let $E$ be the node set and $S$ the nodes with $j\ge1$. Then
$a+u\in E$ and $z f(a+u)=f(a)$ for each $a\in S$. The interpolating
polynomial $F$ over the rationals is nonzero. Its translate
$zF(Y+u)-F(Y)$ has the same degree as $F$, since $z\ne1$, and has
at least $|S|$ distinct zeros. Thus $N=\deg F\ge|S|$.
For **any** subset $T$ of $E$ with $N+1$ elements the leading
coefficient is the Lagrange sum on $T$. Choose the $N+1$ smallest nodes.
For $A=\{0,\ldots,K\}\setminus T$ put

$$
 c_a=(-1)^{K-a}\binom Ka\prod_{h\in A}(a-h)
     =\frac{K!}{\prod_{h\in T,\ h\ne a}(a-h)}.
$$

The sum $\sum_{a\in T}c_a f(a)$ is $K!$ times the nonzero leading
coefficient. The abstract statements are [retain81](Translate81.lean)
and [size81](Retain81.lean). This avoids a sign condition on either
coordinate and avoids a lower bound of the form $|z|>K^u$.

For any positive common divisor $C$ of the $c_a$ we still have

$$
 B=\sum_{a\in T}(c_a/C)f(a)\ne0.
$$

The normalized moment polynomial has order at least $N$ at 1 by
[normalizedMoments79](../stage79/Moments79.lean). Multiply $B$ by
$R^{um}$ and reduce modulo $p^d$. Since $R$ is a unit modulo $p$,
$N\ge D$ gives $p^d\mid B$, even if $p$ divides $C$.

## 3. Counting nodes and bounding the coefficients

Let $\varepsilon\ge1/A_0$. An omitted column contributes zero to
$|S|$, which is at least the negative real lower bound for that
column. In each other column use $\lfloor y\rfloor\ge y-1$.
Consequently

$$
 \frac ND\ge\frac{|S|}D\ge
 \frac{2\lambda n}u\left(H-\frac{n-1}{2u}\right)-\frac{n\varepsilon}u .
$$

Choose

$$
 H=\frac{u/n+\varepsilon}{2\lambda}+\frac{n-1}{2u},
 \qquad K_* =2\lambda H+\frac{(n-1)s\varepsilon}u,\qquad x_*=K_*-1 .
$$

The lower bound equals 1, which suffices for divisibility. We have
$K/D\le K_*$. The program requires $H<1$ and $x_*>0$.

For a node of increasing rank $i$ from zero the absolute denominator
in the formula for $c_a$ is at least $i!(N-i)!$. It follows that

$$
 \sum |c_a|\le2^N K!/N!\le2^N K^{K-N}.
$$

With $C=1$, $K\ge N\ge D>u$ and $N\ge D$, the logarithm of the
coefficient sum divided by $D$ is at most

$$
 J_1=0.694+x_*\log K .
$$

For the normalized estimate, group all omitted nodes by residue modulo
$u$. In each residue before taking $T$ the occupied indices form an
interval in an arithmetic progression. Taking the smallest $N+1$
nodes truncates each such interval at one end. Thus all $K-N$ omitted
nodes form at most $2u$ disjoint progressions of step $u$.

For a progression of length $l$ the part of $l!$ coprime to $u$
divides the product of differences from every retained index. See
[progression81](Factor81.lean). By the factorial valuation formula
this divisor is at least $l!/L(u)^l$, where

$$
 L(u)=\prod_{\ell\mid u,\ \ell\ \mathrm{prime}}\ell^{1/(\ell-1)} .
$$

Their product is a common divisor $C$. With $a=K-N$, using
$l!\ge(l/e)^l$ and convexity of $l\log l$ gives
$C\ge(a/(2euL(u)))^a$, with the empty product interpreted as 1.
Hence the normalized logarithmic cost per $D$ is at most

$$
 J_2=0.694+x_*\left(1+\log\frac{2uK_*}{x_*}+\log L(u)\right).
$$

Indeed for fixed $K$, the bound
$0.694N+(K-N)\log(2euKL(u)/(K-N))$ decreases with $N$ because
$\log(2uKL(u)/(K-N))>0.694$. Substitute $N=D$ and use monotonicity
in $K$ up to $K_*D$. The formulas extend by continuity at $K=N$.

Either test $H+J_i/(bP_{\min})<1$ with $P_{\min}\le P$ gives
$0<|B|<p^d$, a contradiction.

## 4. Exact finite check

[screen81.py](screen81.py) always uses
$\lambda=\min(6,buk/w_{\max})$ and skips a range immediately if
$2bk\ge w_{\max}$. It keeps a candidate whenever a range cannot be
excluded. The following cases cover every $d$ and $p$ in scope.

* If $A_0>10000$, set $\varepsilon=1/10000$, $n=u$ and use the
  global $d<690000000000000$. The lower endpoints $v=31,100,1000$
  split $t/w=P/\log3$ into three intervals, with the last unbounded.
  Use $P_{\min}=\max(34.5,1.098v)$ and the smallest applicable
  ceiling from [Caps80](../stage80/Caps80.lean),
  [Finer80](../stage80/Finer80.lean) and [Caps81](Caps81.lean).
* If $1<A_0\le10000$, for $j=0,\ldots,13$ cover
  $2^j\le A_0\le\min(2^{j+1},10000)$ and take
  $\varepsilon=2^{-j}$. Thus $d_{\max}=bu\min(2^{j+1},10000)$.
  Use $P_{\min}=34.5$ and try $n=u,u-1,\ldots,1$ until successful.
  [Short81](Short81.lean) supplies the first four ceilings below and
  [smallDegree80](../stage80/Outer80.lean) the last.

| Upper limit on d | Strict ceiling on w |
|---:|---:|
| 2880 | 144 |
| 5544 | 168 |
| 69696 | 264 |
| 17000000 | 400 |
| 68340000 | 784 |

All costs use rational bounds. For $J_1$, $K\le K_*d_{\max}/b$ is
bounded above by a power of two using the bit length of the ceiling.
For $J_2$ the argument of the logarithm is rounded up to an integer.
The logarithms use the rational upper bounds in
[screen80.py](../stage80/screen80.py), with the geometric tail after
13 terms of the inverse hyperbolic tangent series.

The first pass starts with 2554 pairs under $b\le324$, $bu\le6834$,
$u\le1139$, $6\mid b$, odd $u\ge3$. Exactly 306 pairs remain.
For these pairs the inequalities $2bk<w_{\max}$ and $\gcd(k,u)=1$
give 9891 preliminary triples. Use [sharp81](Cubic81.lean) in the
cubic case and the second pass with the true multiplier. The 652
survivors are distinct. Their maximum $buk$ is 1098, attained at
$(6,183,1)$. The largest upper bound used for any successful test is
at most $0.99999897$, rounded upward. This comparison uses exact
fractions.

The program checks equality with the arithmetic description in
[Candidates81](Candidates81.lean) and inclusion in the old CSV. The
older CSV is read only after the new computation. Reproduce the checks
with `python3 screen81.py` with assertions enabled. Use `--pairs` or
`--triples` to print the lists. The global deduction for $u\ne3$
is the premise called `screen` in screened81.
