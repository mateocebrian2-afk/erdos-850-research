# A bivariate interpolation bound for the inverse family

**Status.** This is a mathematical proof on paper. The interpolation,
nonvanishing and coefficient estimates below have not been formalized in
Lean. The accompanying Lean results supply the analytic inputs stated
below. No assertion about unrestricted Erdős #850 follows.

## Statements and inputs

Use the hypotheses of `Cubic850.Family850`, with $c<a$ and
$p>970000000000000$. The inverse equations, after the reduction $r=1$,
are
$$
 X=2^a p^b,\quad x=1+X=3q,\quad T=t-u,\quad x^u3^T=1+2^c p^d.
$$
Write $w=t\log 3/\log p$, $v=T\log 3/\log p$ and $D=d/b$.
Logarithms without a subscript are natural logarithms.

1. **Without Matveev**, the rectangular argument below gives
   $bu<18w$ with no upper bound on $2^a$ or $u$.
2. **Using the external proposition** `Stage78.MatveevQThree78`,
   the triangular argument and the refinement in section 6 give
   $$
   bu\le1674,\qquad u\le279,\qquad b\le558,\qquad
   w<1502,\qquad d<122000000000000.
   $$
   The finite list of exponent pairs is still a list of candidates.
   These conclusions leave $p$ unbounded.

For clarity, the following are the previously established inputs from the
stage 29 archive and stages 77–78.

* $6\mid b$, $b\ge6$, $u\ge3$ odd, $t$ odd, $t>2u$, $p$ an odd prime,
  $2^c\le4T$, $p^{2b}<3^T$ and $d>(u+2)b$. See
  `positive_core`, `algebraic_reduction` and `extremosFuertes21`.
  Thus $2b<w$, $T\ge4$, $3^T>2^c+1$ and
  $u\log_p x<d$ by the shifted equation.
* $d^3<q$ and $3^t q^u\le3^{256p^3}$ follow from
  `general23` (the `Strip850.small` field) and `alturaP23`.
  In particular $d<8.16p^3$ since $\log p>34.5$ and $\log3<1.099$.
  These archived statements are used in part 1. In part 2 the upper
  bounds on $d$ also follow directly from the analytic inputs.
* [Growth78.lean](Growth78.lean) gives $d>\exp(0.835\sqrt w-3)$
  when $w\ge784$. [AnyDegree78.lean](AnyDegree78.lean), using the
  proposition above, gives $d<uC(u)$ where
  $C(u)=361000000000+13350000000\log u$.

## 1. Integer interpolation

Let $E$ be a set of $N+1$ different integers in $[0,K]$ and let
$A=\{0,\ldots,K\}\setminus E$. For $k\in E$ put
$$
 c_k=(-1)^{K-k}\binom Kk\prod_{h\in A}(k-h)
     =\frac{K!}{\prod_{h\in E,\ h\ne k}(k-h)}.
$$
The polynomial $P(z)=\sum_{k\in E}c_k z^k$ is divisible in
$\mathbb Z[z]$ by $(z-1)^N$. Indeed the coefficient of $(z-1)^i$
in its Taylor expansion is the alternating binomial sum of the values
of $\binom{k}{i}\prod_{h\in A}(k-h)$, a polynomial of degree
$i+K-N<K$ for $i<N$. Its $K$th forward difference vanishes. Division
of all the coefficients by a common positive integer preserves this
property since the Taylor coefficients still vanish over the rationals
and the divisor is monic.

If $k$ has rank $s$ starting at zero in the increasing ordering of $E$,
the absolute denominator in the right hand formula is at least
$s!(N-s)!$. Thus
$$
 \sum |c_k|\le 2^N K!/N!
 \le 2^N ((K+N+1)/2)^{K-N}.
 \tag{1}
$$
The last inequality is the arithmetic-geometric mean inequality for
$N+1,\ldots,K$. We also use the simpler estimate $2^N K^{K-N}$.

For $k<k'$ in $E$ with $h=k'-k\le4$, the formula for $c_k$ gives
$$
 \left|\frac{c_k}{c_{k'}}\right|\le
  3\prod_{i=1}^{k}(1+h/i)=3\binom{k+h}h\le 3 K^h .
 \tag{2}
$$
Nodes above $k'$ contribute factors less than one. Nodes strictly between
the pair contribute at most $\prod_{i=1}^{h-1}\max(1,(h-i)/i)\le3$.
For $h=1$ the sharper bound $K$ suffices.

## 2. A rectangular argument independent of the binary height

For $u\le35$ we have $bu<18w$ from $2b<w$. Suppose $u\ge37$ and,
for a contradiction, $bu\ge18w$. Choose the even integer
$r_0=2\lfloor 3u/8+1/2\rfloor$, put $\rho=r_0/u$,
$n=r_0-1$, $m=\lfloor\lceil D\rceil/r_0\rfloor$ and take
$$
 E=\{k=u(m-j)+i:0\le i\le n,\ 0\le j\le m\},
 \quad K=um+n,\quad N=r_0(m+1)-1.
$$
The nodes are distinct, $N\ge\lceil D\rceil$, and $|\rho-3/4|\le1/u$.
The integer $F=\sum_{i,j}c_k x^i(3^T)^j$ satisfies
$x^{um}F\equiv P(x)\pmod {p^d}$ since $x^u3^T\equiv1$.
As $p^b\mid x-1$ and $p\nmid x$, this implies $p^d\mid F$.

The coefficient at the largest $i$ in each row is positive because
each higher row has even size. The signs in each row alternate.
In the following bounds $K<d$, so $x=3q>3d^3>K$.
By (2) with $h=1$, the magnitudes within a row increase strictly
with $i$. Each row sum is positive, so $F>0$.

For the size estimate use
$$
 \frac K D\le\rho+\frac{1+1/u}{\rho},\qquad
 \frac{K-N}{D}\le (1/\rho-1)(1+1/u).
$$
Here $m\le(D+1)/r_0$ and $D>u$. The first expression is less than
$2.15$ on $0.722\le\rho\le0.778$, using $u\ge37$ and convexity
in $\rho$. Hence $K<d$ and $K<3p^3$, giving $\log_p K<3.032$.
By (1), $u\log_p x<d$, and $v\le w\le bu/18$,
$$
 \frac{\log_p F}{d} \le
 \rho-1/u+\frac{1+1/u}{18\rho}
 +\frac{0.694}{207}\left(\rho+\frac{1+1/u}\rho\right)
 +\frac{3.032}{6}(1/\rho-1)(1+1/u).
$$
The coefficient of $1/u$ is less than $-0.7$ throughout the interval.
The constant term is convex in $\rho$. At the endpoints $0.722,0.778$
it is below $1.002$, and at $0.735,0.765$ below $0.9999$.
Use the first pair for $37\le u\le66$ and the second for $u\ge67$.
This proves $0<F<p^d$, a contradiction.

## 3. The analytic reduction

From now on use the stated Matveev hypothesis. Define
$$
 W(s)=\left(\frac{3+\log(sC(s))}{0.835}\right)^2 .
$$
For $s\ge3$ this is increasing, $W(3)>784$, and $W(s)/s$ is decreasing.
For the last assertion the logarithmic derivative with respect to
$\log s$ of $W(s)$ is
$2(1+13350000000/C(s))/(3+\log(sC(s)))<1$.
Thus $w<W(u)$ in both ranges of the exponential bound.
As $6\cdot6500>18W(6500)$, part 1 gives $u<6500$.
In particular $d<4\cdot10^{15}$.

If $D/u\le10000$, then $d\le10000bu<180000w$. This forces
$w<784$, since $\exp(0.835\sqrt w-3)/w$ increases for $w\ge784$
and already exceeds $180000$ at the endpoint.

## 4. A triangular interpolation with a signed square root

Choose $Z=\pm3^{T/2}$ with $Z\equiv1\pmod p$, possible because
$3^T\equiv1\pmod p$. Set $R=x^{(u+1)/2}Z$.
Then $R^2\equiv x$ and $R^u Z\equiv1\pmod {p^d}$.
Moreover $R\equiv1\pmod {p^b}$, by $p^b\mid R^2-1$,
$R\equiv1\pmod p$ and $p$ odd.

Assume $bu\ge\lambda w$ and choose $0<H<1$ with $Hu\ge1$.
Put $s=u^2/(2\lambda D)$, $m=\lfloor(Hu-1)/s\rfloor$.
For $0\le j\le m$ take a row of length
$r_j=1+\lfloor Hu-sj\rfloor$ with nodes
$$
 k=2i+u(m-j),\quad 0\le i<r_j,\qquad K=um+2(r_0-1).
$$
The lengths decrease weakly and $2\le r_j\le u$. All nodes are
distinct, since $k$ modulo $u$ determines $i$ and $u$ is odd.

We arrange signs before forming the coefficients. Keep the largest node
$k_j$ of each row. These nodes decrease with $j$ and successive ones are
at least $u$ apart. The sign of $c_{k_j}$ is $(-1)$ raised to the
number of retained nodes larger than $k_j$. Starting at $j=1$ and
proceeding up to $m$, delete the penultimate node $k_{j-1}-2$ of the
previous row if needed to make $c_{k_j}Z^j>0$. This available node
lies strictly between $k_j$ and $k_{j-1}$. Its deletion toggles the
desired sign without affecting any earlier choice. Row zero needs no
adjustment. Let $E$ be the resulting node set and $N=|E|-1$.

For $F=\sum c_k x^i Z^j$ summed over retained nodes,
$$
 R^{um}F\equiv P(R)\pmod {p^d}.
$$
Consequently $N\ge D$ implies $p^d\mid F$. These statements remain
true after dividing all the coefficients by a common positive divisor,
by applying the polynomial argument again to the normalized coefficients.
In all uses below $K<d$ and $d>5$. Within each row consecutive retained
nodes differ by $h=2$ or $4$. By (2) the ratio of the smaller-index term's
magnitude to the next one's is at most
$3K^h/x^{h/2}<1/2$ since $x>3d^3$. Thus the leading term dominates
the sum of the other magnitudes in that row. The chosen signs imply
$F>0$.

Each monomial has magnitude at most $p^{Hd}$ because
$$
 i\log_p x+jv/2\le (Hu-sj)d/u+jbu/(2\lambda)=Hd.
$$
It remains to make the coefficient sum less than $p^{(1-H)d}$.

### Counting the nodes

Put $A_0=D/u$. The bounds used below are
$$
 \begin{split}
 K/D&\le2H(\lambda+1/A_0),\\
 N/D&\ge\lambda(H^2-H/u),\\
 N/D&\le\lambda H^2+2\lambda H/u+(1+1/u)/A_0 .
 \end{split} \tag{3}
$$
The first follows from $m\le Hu/s$. For the second, at most $m$
nodes were deleted, so $N\ge\sum_{j=0}^m\lfloor Hu-sj\rfloor$.
For each integer $i=1,\ldots,\lfloor Hu\rfloor$ at least
$(Hu-i)/s$ rows contribute a cell at level $i$.
The sum of these lower bounds is at least $Hu(Hu-1)/(2s)$.
For the upper bound sum $1+Hu-sj$ over the rows. The decreasing
linear part contributes at most $Hu+(Hu)^2/(2s)$ by integration,
and the ones contribute at most $1+Hu/s$.

### A common divisor for the omitted nodes

This refinement is needed only for large $A_0$. Before the sign
deletions, split the missing nodes of $[0,K]$ according to $k$ modulo
$u$. For each $0\le i<u$, the possible nodes $2i+u(m-j)$ in that
interval correspond to consecutive integral $j$. Within $[0,m]$
the retained ones have $j$ in an initial interval, possibly empty.
There may be an extra missing node at $j=-1$, but none with $j<-1$,
since $K<u(m+2)$. The possible node at $j=m+1$ continues the
missing tail. Thus all omissions except at most $u+m$ form at most
$u$ progressions of step $u$, one per residue. This includes the
allowance of $m$ exceptional sign deletions.

For a progression of length $l$, the product of its differences from
any retained node is divisible by the part of $l!$ coprime to $u$.
For each prime power $P$ coprime to $u$, every $P$ consecutive
terms give one multiple of $P$. The factorial part is at least
$l!/L(u)^l$, where
$$
 L(u)=\prod_{\ell\mid u,\ \ell\ {\rm prime}}\ell^{1/(\ell-1)}
$$
by the factorial valuation formula. Multiplying the divisors over
these disjoint progressions gives a common divisor of all $c_k$.
If $S$ is the total length, the divisor is at least
$(S/(e u L(u)))^S$ by $l!\ge(l/e)^l$ and convexity of $l\log l$,
with the zero-length factor set to one.

For an interval $U_0\le u\le U_1$ and $A_0\ge10000$, put
$$
 \begin{split}
 k_* &= 2H(\lambda+0.0001),\qquad x_*=k_*-1,\\
 n_* &=\lambda H^2+2\lambda H/U_0+0.0001(1+1/U_0),\\
 B_* &=(k_*+n_*+0.0001/U_0)/2,\qquad
 E_*=2\lambda H/U_0+0.0001 .
 \end{split}
$$
If $N\ge D$, (3) gives $K-N\le x_*D$,
$(K+N+1)/2\le B_*D$, $K-N-S\le E_*D$.
Let $L_*$ be an upper bound on $L(u)$. By (1), after normalization,
the logarithm of the coefficient sum divided by $D$ is at most
$$
 0.694 n_*+
 x_*\log\left(\frac{e B_* U_1 L_*}{x_*}\right)+36 E_* .
 \tag{4}
$$
Indeed the progression contribution at $z=S/D$ is bounded by
$z\log(e B_* U_1 L_*/z)$, increasing for $0\le z\le x_*$
in each case below. The unnormalized exceptions each cost at most
$\log K<36$ since $K<d<4\cdot10^{15}$.

## 5. Numerical applications

Assume either $bu>2034$ or $u\ge335$. In the second case with
$b\ge12$ the first inequality holds as well. If $u=3$ then
$2b<w<W(3)<1357$ forces $b\le678$, so $u\ge5$.
Each row of the following tables is an exclusion. The parameter
$\lambda$ satisfies $bu\ge\lambda w$ in its stated range.
Each has $K<d$ by (3), and its column $N/D$ is a strict lower
bound from (3).

When $A_0\le10000$ we have $w<784$, so $bu/w\ge2010/784>2.56$
for $b=6$ and $bu/w>2034/784>2.58$ for $b\ge12$.
When $A_0\ge10000$, for $5\le u\le19$ use $W(19)<1530$,
and for $21\le u\le79$ use $W(79)<1671$. The last two rows
use $bu>2034$ and $6\mid b$ to get the indicated lower bounds
on $b$. For these four rows the simple form of (1) suffices.
With $k_*=2H(\lambda+1/A_{\min})$, the upper bound in the final column
is for $H+(0.694+(k_*-1)\log K)/(34.5 b)$, using $N\ge D$
and $K>2$. Use $\log K<20$ in the first two rows from
$D\le10000u$, and $\log K<33$ in the last two from $d<80C(80)$.

| $A_{\min}$ | $u$ | $b\ge$ | $\lambda$ | $H$ | $N/D>$ | Upper bound |
|---:|:---|---:|---:|---:|---:|---:|
| 1 (small case) | 335–6499 | 6 | 2.56 | .630 | 1.011 | .98 |
| 1 (small case) | 5–6499 | 12 | 2.58 | .740 | 1.030 | .96 |
| 10000 | 5–19 | 108 | 1.32 | .980 | 1.009 | .995 |
| 10000 | 21–79 | 30 | 1.21 | .940 | 1.014 | .982 |

For the other ranges $A_0\ge10000$. In the first five rows below
use monotonicity of $6u/W(u)$ at $U_0$. In the last row use
$bu>2034$ and $W(339)<1822$. To cover all possibilities, apply
the first two rows for any $b$, the next three to the isolated
odd values, and the last row for $b\ge12$ and $81\le u\le333$.
The last column is a strict upper bound for $H$ plus (4) divided
by $34.5b$, so $F<p^d$ in every row.

| $U_0$ | $U_1$ | $b\ge$ | $\lambda$ | $H$ | $L_*$ | $N/D>$ | Upper bound |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 399 | 6500 | 6 | 1.300 | .8820 | 5.0 | 1.008 | .961 |
| 341 | 400 | 6 | 1.120 | .9470 | 3.6 | 1.001 | .999 |
| 339 | 339 | 6 | 1.116 | .9490 | 2.0 | 1.001 | .997 |
| 337 | 337 | 6 | 1.110 | .9510 | 1.1 | 1.0007 | .995 |
| 335 | 335 | 6 | 1.104 | .9535 | 1.6 | 1.0005 | .999 |
| 81 | 339 | 12 | 1.116 | .9560 | 3.6 | 1.006 | .984 |

For the $L_*$ column, $s^{1/(s-1)}$ decreases for $s>1$.
An odd integer at most $6500$ has at most four distinct prime
factors and one at most $400$ has at most three. The first four
odd primes give a product below $5$ and the first three below $3.6$.
For the three singletons use $339=3\cdot113$, $337$ prime,
$335=5\cdot67$.

Every row now contradicts $0<F$ and $p^d\mid F$. This proves
$bu\le2034$ and $u\le333$. The bound on $b$ follows from $u\ge3$.
Finally $W(333)<1820$ and $333 C(333)<147000000000000$ give
the other claimed bounds.

## 6. Refinement with the two additional ternary plans

The bounds above give $d<147000000000000$. The Lean theorem
[globalShift78](Global78.lean) takes this last inequality as an explicit
premise and gives $w<1502$. It uses the two rational plans in
[GlobalPlans78.lean](GlobalPlans78.lean) on $[1502,1520]$ and $[1520,1860]$
and the exponential estimate above that range.

We now claim
$$
 bu\le 1674,\qquad u\le279,\qquad b\le558,\qquad d<122000000000000.
$$
Assume instead $bu>1674$. Then $bu\ge1680$ as $6\mid b$. The case $u=3$
is impossible by [bounded78](Box78.lean), which gives $b\le558$ using
the same Matveev input. Hence $5\le u\le333$. Reapply section 4 with the
following sharper choices.

* If $A_0\le10000$ then $w<784$, so $bu/w>2.14$. For $b=6$ we have
  $u\ge281$ by oddness. For $b\ge12$ use $u\ge5$. In both ranges
  $\log K<17$ from $D\le10000u$ and (3).
* If $A_0\ge10000$ and $5\le u\le15$, then $b\ge114$ and
  [box78](Box78.lean) gives $w<1248$. Thus $bu/w>1.32$.
  Here $\log K<33$ follows from $K<d<15C(15)$.

For these three cases the simple coefficient bound suffices. The two
bounds in the last columns are strict. As in section 5, the final column
bounds the logarithm to base $p$ of the absolute coefficient estimate
times the monomial estimate, divided by $d$.

| $A_{\min}$ | $u$ | $b\ge$ | $\lambda$ | $H$ | $N/D>$ | Upper bound |
|---:|:---|---:|---:|---:|---:|---:|
| 1 (small case) | 281–333 | 6 | 2.14 | .690 | 1.013 | .968 |
| 1 (small case) | 5–333 | 12 | 2.14 | .800 | 1.027 | .968 |
| 10000 | 5–15 | 114 | 1.32 | .980 | 1.009 | .994 |

For $A_0\ge10000$ and $u\ge17$ use $bu/w>1680/1502>1.118$.
When $17\le u\le39$ we have $b\ge48$. For $41\le u\le333$
the only possible value of $b<12$ is six, which forces $u\ge281$.
The bound $L(u)<3.6$ holds throughout. Applying (4) gives the table.

| $U_0$ | $U_1$ | $b\ge$ | $\lambda$ | $H$ | $N/D>$ | Upper bound |
|---:|---:|---:|---:|---:|---:|---:|
| 281 | 333 | 6 | 1.118 | .948 | 1.0009 | .999 |
| 41 | 333 | 12 | 1.118 | .959 | 1.002 | .989 |
| 17 | 39 | 48 | 1.118 | .977 | 1.002 | .985 |

All six rows give $K<d$, $N>D$ and $0<F<p^d$, the required contradiction.
Consequently $bu\le1674$, which implies the bounds on $u,b$. The degree bound
uses $279C(279)<122000000000000$.

Write $b=6k$. For odd $3\le u\le279$ the product bound is exactly
$1\le k\le\lfloor279/u\rfloor$. Summing gives **628 pairs**.
The [CSV file](candidates78.csv) enumerates this outer set. Lean proves
membership under the product hypothesis and its list length in
[mem78 and count78](Global78.lean). These are not verified solutions or a
list of primes. The interpolation implication to the product bound in
sections 1–6 remains a paper proof.

## 7. A finite multiplier for the shift

Under the hypotheses of section 6 let $H=\gcd(T,p-1)$ and $k=T/H$.
Both $T$ and $p-1$ are even. By the order of $3$ modulo $p$ and
Fermat's theorem, $p\mid 3^H-1$. The bound on $t$ in
[shiftLimit78](ShiftLimit78.lean) gives $p\nmid T$. In the factorization
of $3^T-1$ by $3^H-1$, the geometric sum is $k$ modulo $p$, hence a
unit modulo $p$. As $p^b\mid 3^T-1$, this proves $p^b\mid 3^H-1$.
Exactly one of $3^{H/2}\pm1$ is a multiple of $p^b$ and is even, so
$2p^b\le 3^{H/2}+1$. Therefore
$$
 2bk < T\log_p3 < w < 1502,\qquad \gcd(k,u)=1.
$$
The coprimality follows from $\gcd(t,u)=1$ in the original reduction.
Thus $k\le125$. Use the smaller upper bounds from box78 for $u\le15$.
These tests leave **22060 triples** $(b,u,k)$ in the outer set.
For $b=6,u=3$ there are **62** multipliers, the integers from 1 to 93
coprime to 3. This gives a finite set of ratios $T/H$. It does not bound
$H$ itself independently of $p$.

## Reproducing the scalar checks

The Python block below uses only rational arithmetic. It checks the bounds
in all four tables, including the decimal margins. It does not evaluate giant
interpolation polynomials or certify the symbolic argument.

```python
from fractions import Fraction as Q

def core(x):
    # 1 <= x <= 2. Bound the Taylor tail by a geometric series.
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**(2*j + 1)/(2*j + 1) for j in range(20))
    return lo, lo + 2*z**41/(41*(1-z*z))

def lg(x):
    x = Q(x)
    assert x >= 1
    n = 0
    while x >= 2:
        x /= 2
        n += 1
    a, b = core(x)
    c, d = core(Q(2))
    t = 10**12
    return Q(((a+n*c)*t)//1, t), Q(((b+n*d)*t)//1+1, t)

def logup(x):
    return lg(x)[1]

assert lg(970000000000000)[0] > Q('34.5')
assert logup(3) < Q('1.099') and logup(2) < Q('.694')
assert 256*Q('1.099')/Q('34.5') < Q('8.16')
assert Q('2.15')*Q('8.16')/6 < 3
assert 3 + Q('1.099')/Q('34.5') < Q('3.032')
for r in map(Q, ['.722','.778','.735','.765']):
    v = r + 1/(18*r) + Q('.694')*(r+1/r)/207 + Q('3.032')*(1/r-1)/6
    assert r+(1+Q(1,37))/r < Q('2.15')
    assert v-r-Q('.694')*r/207-1 < Q('-.7')
    assert v < (Q('.9999') if abs(r-Q('.75')) <= Q('.015') else Q('1.002'))

def upperD(u):
    return u*(361000000000 + 13350000000*logup(u))

def W(u):
    return ((3+logup(upperD(u)))/Q('.835'))**2

assert lg(3*361000000000)[0]+3 > Q('.835')*28
assert logup(180000*784) < Q('.835')*28-3
assert 18*W(6500) < 6*6500 and upperD(6500) < 4*10**15
assert logup(4*10**15) < 36 and logup(upperD(80)) < 33
assert W(3) < 1357 and W(19) < 1530 and W(79) < 1671 and W(339) < 1822
assert W(333) < 1820 and upperD(333) < 147000000000000
assert 2010 >= 784*Q('2.56') and 2034 >= 784*Q('2.58')
assert 2034 >= 1530*Q('1.32') and 2034 >= 1671*Q('1.21')
assert 2034 >= 1822*Q('1.116')
for A,u,b,l,h,y,low,high in [
    (1,335,6,'2.56','.630',20,'1.011','.98'),
    (1,5,12,'2.58','.740',20,'1.030','.96'),
    (10000,5,108,'1.32','.980',33,'1.009','.995'),
    (10000,21,30,'1.21','.940',33,'1.014','.982')]:
    l,h = Q(l),Q(h)
    k = 2*h*(l+Q(1,A))
    assert k < b and l*(h*h-h/u) > Q(low) > 1
    assert A != 1 or logup(k*6500*10000) < y
    assert h+ (Q('.694')+(k-1)*y)/(Q('34.5')*b) < Q(high) < 1

for u,U,b,l,h,L,primes,low,high in [
    (399,6500,6,'1.3','.882','5',[3,5,7,11],'1.008','.961'),
    (341,400,6,'1.12','.947','3.6',[3,5,7],'1.001','.999'),
    (339,339,6,'1.116','.949','2',[3,113],'1.001','.997'),
    (337,337,6,'1.11','.951','1.1',[337],'1.0007','.995'),
    (335,335,6,'1.104','.9535','1.6',[5,67],'1.0005','.999'),
    (81,339,12,'1.116','.956','3.6',[3,5,7],'1.006','.984')]:
    l,h,L = Q(l),Q(h),Q(L)
    assert u == 81 or l*W(u) < 6*u
    assert sum(logup(s)/(s-1) for s in primes) < lg(L)[0]
    assert l*(h*h-h/u) > Q(low) > 1
    e = Q(1,10000)
    k = 2*h*(l+e)
    n = l*h*h+2*l*h/u+e*(1+Q(1,u))
    B = (k+n+e/u)/2
    E = 2*l*h/u+e
    x = k-1
    assert k < b and 0 < x < B*U*L
    cost = Q('.694')*n+x*(1+logup(B*U*L/x))+36*E
    assert h+cost/(Q('34.5')*b) < Q(high) < 1
# Section 6
assert logup(upperD(279)) < lg(122000000000000)[0]
assert 1680 > Q('2.14')*784 and 1680 > Q('1.32')*1248
assert 1680 > Q('1.118')*1502
assert 6*279 < 1680 and 42*39 < 1680 and 108*15 < 1680
for A,u,b,l,h,y,low,high in [
    (1,281,6,'2.14','.690',17,'1.013','.968'),
    (1,5,12,'2.14','.800',17,'1.027','.968'),
    (10000,5,114,'1.32','.980',33,'1.009','.994')]:
    l,h = Q(l),Q(h)
    k = 2*h*(l+Q(1,A))
    assert k < b and l*(h*h-h/u) > Q(low) > 1
    assert A != 1 or logup(k*333*10000) < y
    assert h+ (Q('.694')+(k-1)*y)/(Q('34.5')*b) < Q(high) < 1

for u,U,b,h,low,high in [
    (281,333,6,'.948','1.0009','.999'),
    (41,333,12,'.959','1.002','.989'),
    (17,39,48,'.977','1.002','.985')]:
    l,h,L,e=Q('1.118'),Q(h),Q('3.6'),Q(1,10000)
    assert l*(h*h-h/u) > Q(low) > 1
    k = 2*h*(l+e)
    n = l*h*h+2*l*h/u+e*(1+Q(1,u))
    B = (k+n+e/u)/2
    E = 2*l*h/u+e
    x = k-1
    assert k < b and 0 < x < B*U*L
    cost = Q('.694')*n+x*(1+logup(B*U*L/x))+36*E
    assert h+cost/(Q('34.5')*b) < Q(high) < 1
assert sum(279//u for u in range(3,280,2)) == 628
from math import gcd
cuts = {3:1128, 5:1164, 7:1188, 9:1212, 11:1224, 13:1236, 15:1248}
triples = [(b,u,k) for u in range(3,280,2) for b in range(6,1674//u+1,6)
           for k in range(1,(cuts.get(u,1502)-1)//(2*b)+1) if gcd(u,k)==1]
assert len(triples) == 22060 and max(k for b,u,k in triples) == 125
assert sum((b,u)==(6,3) for b,u,k in triples) == 62
print('All scalar checks passed.')
```
