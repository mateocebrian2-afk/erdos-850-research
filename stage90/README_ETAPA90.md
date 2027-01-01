# Stage 90 — Multiplicity changes in arbitrary triples and a smaller exponent list

This is a partial result on Erdős #850. A match means that $0<x<y$ and
$x+i,y+i$ have the same prime divisors for $i=0,1,2$.
Sections 1–3 concern arbitrary supports. Section 4 concerns the special
two-equation family of stages 87–89. There is no reduction of all matches
to that family here.

## 1. An inequality for every height and arbitrary multiplicities

Put $X=x+1$, $Y=y+1$, $C=15\,147\,000$. Define

$$
 E=\operatorname{lcm}_{0\le i\le2}
 \frac{y+i}{\gcd(y+i,(x+i)^5)}.
$$

This is the smallest positive multiplier such that
$y+i\mid E(x+i)^5$ for all three positions. Its valuation at $p$ is
$\max_i(\nu_p(y+i)-5\nu_p(x+i))_+$.

[`Stage90.allHeights90`](Strip90.lean) assumes only $0<x<y$
and the same prime divisors for $X$ and $Y$. It gives

$$
 \begin{aligned}
 Y\le X^2 &\implies [y(y+1)(y+2)]^3 < C X^{17} E^3,\\
 Y\ge X^2 &\implies Y < C X E^3.
 \end{aligned}
$$

The result applies in particular to every match. No limit on the
number of primes, their size, the multiplicities or the height ratio
is required. The proof uses only standard Lean axioms.

### Consequences at a factor of five


* [One-sided bound](Strip90.lean), `Stage90.oneSided90`. Suppose
  $X\ge15\,147\,000$ and $y+i\mid(x+i)^5$ for each of the three
  positions. It suffices that $X,Y$ have the same prime divisors.
  Then
  $$
     Y<X^2,\qquad [y(y+1)(y+2)]^3<15\,147\,000\,X^{17}.
  $$
  In particular $y<(15\,147\,000)^{1/9}X^{17/9}$. The proof uses
  only standard Lean axioms. The inequality on multiplicities is
  one-sided. There is no restriction on decreases.
* [Comparable heights](Balance90.lean), `Stage90.multiplicityFive90`.
  Suppose $(y-x)^2\le5xy$, equivalently
  $y/x\le(7+3\sqrt5)/2$. At some position and prime, one multiplicity
  exceeds five times the other. This holds for every $x>0$. For a
  match both multiplicities at this prime are positive, so one
  entry is divisible by the sixth power of the prime.

Consequently, if every pair of corresponding positive multiplicities
of a match differs by a factor at most five and $X\ge15\,147\,000$,
[`Stage90.strip90`](Strip90.lean) gives

$$
 \frac{7+3\sqrt5}{2}x<y,\quad Y<X^2,\quad
 [y(y+1)(y+2)]^3<15\,147\,000 X^{17}.
$$

The formal statement uses $5xy<(y-x)^2$ for the lower bound.
This leaves both a range of heights and the possibility of larger
multiplicity changes. Neither condition alone rules out a match.

## 2. A one-sided polynomial and why it cannot vanish

The weighted interpolation method is related to
[THREE_RATIOS](../THREE_RATIOS.md) and [TWO_SIDED](../TWO_SIDED.md).
Here the same polynomial works on both sides of $Y=X^2$.
[GrowthForm90](GrowthForm90.lean) defines the integer polynomial $F$.
The construction in [makeGrowth90.py](makeGrowth90.py) starts with
the 31 monomials $X^iY^j$ with $i+j$ odd, $i+2j\le17$ and $i+5j\ge15$.
At $(1,1)$ kill the 30 coefficients of local weight below 15.
Odd parity takes care of $(-1,-1)$. The proof in Lean only uses the
resulting polynomial identities, so it requires no rank assertion.

For $i=0,1,2$, put $s=x+i$, $t=y+i$. In each of the three local
expansions [GrowthLocal90](GrowthLocal90.lean) writes

$$
 F(X,Y)=s^{15}A+s^{10}tB+s^5t^2C+t^3D
$$

with integer coefficients evaluated at $s,t$. If $t\mid e s^5$, then
$t^3\mid e^3 F(X,Y)$. The three upper entries are pairwise coprime
apart from a possible common factor 2 at the endpoints. Hence
[GrowthJoin90](GrowthJoin90.lean) gives

$$
   (Y^3-Y)^3\mid8e^3 F(X,Y)
$$

when the same $e>0$ works at all positions. For instance one can take
the least common multiple of the three integers
$(y+i)/\gcd(y+i,(x+i)^5)$.

### Above the square

When $X\ge2$ and $Y\ge X^2$ we have

$$
 0<Y F(X,Y)<1\,893\,375 X(Y^3-Y)^3 .
$$

[GrowthSign90](GrowthSign90.lean) checks positivity of $F$ and of
the difference on the right after setting $X=2+a$, $Y=X^2+b$.
Both have expansions with nonnegative coefficients and positive
constant term. The divisibility then implies
[`Stage90.growth90`](Growth90.lean),

$$
   Y < 15\,147\,000 X e^3.
$$

Taking $e=1$ contradicts $Y\ge X^2$ if $X\ge15\,147\,000$.
This step requires no support equality.

### Below the square

For $0<Y\le X^2$, $X\ge2$, [Band90](Band90.lean) verifies

$$
 |F(X,Y)|<1\,893\,375 X^{17}.
$$

For each choice of sign, multiply $1\,893\,375 X^{17}\pm F$ by
$X^{16}$ and expand it as a sum of $A_j(X)(X^2-Y)^{8-j}Y^j$
for $0\le j\le8$. Each $A_j(2+a)$ has positive constant term and
nonnegative coefficients. [makeBand90.py](makeBand90.py) generates
the identities, which are checked by Lean.

Here nonvanishing matters, because the estimate is on the absolute
value. Reduce $X^5/Y=m/n$ with coprime positive $m,n$.
If $F=0$, multiply the central expansion by $n^3$ and divide by $Y^3$
to get

$$
   m^3A+m^2nB+mn^2C_0+n^3D=0,
$$

where $C_0$ denotes the third local coefficient. Thus $m\mid D(X,Y)$
by coprimality. Also $m\mid X^5$, so each prime of $m$ divides $X$
and hence $Y$. We have $D(0,0)=-570240$, and all the nonconstant
terms of $D$ have total degree at least two.
Consequently any such prime divides $570240=2^7 3^4 5\cdot11$,
and neither 5 nor 11 occurs in $m$ with multiplicity above one.

If $2^{11}\mid m$, then $8\mid X$ and $2\mid Y$, but $D(8a,2b)$
is nonzero modulo 256 by splitting $b$ by parity.
If $3^6\mid m$, then $9\mid X$ and $3\mid Y$, but $D(9a,3b)$ is
nonzero modulo 243 by splitting $b$ modulo 3.
[Nonzero90](Nonzero90.lean) therefore gives
$m\mid2^{10}3^5\cdot5\cdot11=13\,685\,760$.
This contradicts $m\ge X^5/Y\ge X^3$ already at $X\ge240$.
Now take $e=E$ in the divisibility and use the absolute bound on $F$
to get [the height inequality](Height90.lean).
For smaller $X$ the elementary bound
$(Y^3-Y)^3< X^{18}<C X^{17}$ suffices.


## 3. A finite obstruction at comparable heights

Write $d=y-x$, $g_i=\gcd(x+i,y+i)$, $P_i=(x+i)(y+i)$.
Assume $r\le5s$ and $s\le5r$ for the two valuations at every prime
and position. Then $r+s\le6\min(r,s)$, hence $P_i\mid g_i^6$.
The product of the three gcds divides $2d$ since each divides $d$
and only the endpoints can share a factor 2. Multiply $g_0$ by the
remaining integer factor to get three positive integers $u_i$ with
$\prod u_i=2d$ and $P_i\mid u_i^6$.

Write $q_iP_i=u_i^6$. When $d^2\le5xy$,

$$
 q_0 q_1 q_2=\frac{(2d)^6}{P_0P_1P_2}
 \le \frac{64d^6}{(xy)^3}\le8000.
$$

At most one $q_i$ is square. Otherwise two of the $P_i$ are squares.
If their positions are $k=1$ or $2$ apart, write their positive roots
as $U,V$, in increasing order, and the first lower entry as $z$.
Then $2U<2z+d\le3U$, so
$k<V-U<k+1$ by squaring. This is impossible for integers.

The remaining coefficient triples must pass a simultaneous test. For
each modulus try all $x,d$ modulo it, requiring each $q_iP_i$ to be
a sixth power and their product to equal $(2d)^6$ modulo that modulus.
[Balance90](Balance90.lean) checks every coefficient triple by
`native_decide`. [check_balance90.py](check_balance90.py) uses the
variables $x,y$ for an independent [recount](balance-check.log).

| Test | Surviving ordered triples |
|---|---:|
| Product at most 8,000 | 379,742 |
| At most one square | 319,588 |
| Modulo 7, 9, 13 and 16 | 2,967 |
| Then 19, 31, 37 and 43 | 110 |
| Then 27, 64, 25 and 61 | 20 |
| Then 73, 97 and 81 | 4 |
| Finally 49 | 0 |

## 4. Separate application to the two-equation family

Take primes $p\ge5$, $q\ge11$, natural exponents $a,c\ge3$,
$b,d,t,r\ge1$, $u\ge3$ odd, $6\mid b$, $3\mid u$, $t>2u$, and

$$
 2^ap^b+1=3^rq,\qquad 2^cp^d+1=3^tq^u.
$$

[`Stage90.finite90`](Close90.lean) combines the orientation from
[stage 88](../stage88/Close88.lean) with the following consequences.

$$
 9\le u\le1084,\quad b<d,\quad b\le498,\quad
 \log d<53,\qquad d<104200000000000000000000.
$$

Moreover $bu<6508$ or both $b\le132$ and $u\le75$.
[Pairs90](Pairs90.lean) proves that the resulting [list](pairs90.csv)
has **844 distinct pairs**. The first condition accounts for 820 pairs,
and the second adds 24. This removes 1,369 of the 2,213 pairs in
[stage 89](../stage89/README_ETAPA89.md). At $b=6$ there are now 180
values, from 9 to 1083 in steps of six. These are necessary tests only.
[Box90](Box90.lean) also gives the bounds for odd $u\ge9$ without
$3\mid u$ if one supplies $b<d$.

The main change for $c<a$ is the signed square root in
[SmRoot90](SmRoot90.lean). Write $T=t-u$, $x=2^ap^b+1$.
The earlier reduction gives $r=1$, $T$ even, $p^b\mid3^T-1$ and
$x^u3^T=2^cp^d+1$. Choose $z=\pm3^{T/2}$ with $z\equiv1\bmod p^b$.
As $\gcd(2,u)=1$, the interpolation exponents $2i$ are distinct
modulo $u$ on a row of width at most $u$. This halves the cost of the
vertical translations. With width $n+1$, height parameter $m$,
$K=um+2n$, $n<u$ and $d\le(n+1)mb$, the
[interpolation bound](SmEstimate90.lean) reads

$$
 d\log p \le K\log2 + [K-(n+1)m]\log K
 +n\,d\log p/u +m(t-u)\log3/2.
$$

* For $p>970000000000000$, [Large90](Large90.lean) first gives
  $900bu\le d$ whenever $bu\ge5400$. Write $P=\log p$ and $L=\log d$.
  If $P<120$ then $t\log3/P<1400$. For $P\ge120$ and $L<46$ use
  $t\log3/P<2500$. For $L\ge46$ the earlier estimates give
  $P>30000000$. Using respective widths
  $\lfloor Au\rfloor+1$ with $A=0.57,0.53,0.5$ gives
  $bu<\max(6000,2.003(B+4)^2)$ whenever $L<B$ and $B\ge46$.
  First take $B=54$. The resulting bound on $u$ allows $B=53$,
  yielding $bu<6508$.
* For $p\le3^{32}$, [SmCut90](SmCut90.lean) proves
  $t\log3/P<920$, $t<29440$, $bu\le3342$, $u\le557$ and
  $d<474000000000$. The prime cutoff uses a native integer sieve,
  described in the [projective test](project/README_PROJECT90.md).
  The two ranges overlap.
* For $a\le c$, `directTail90` separates the case $u>75$ in the
  previous direct comparison. The other cases use $b\le132$.

### Bounded shift at b = 6

[Project90](Project90.lean) proves that $t<40320$ forces a row of
the finite projective test. [The C++ enumeration](project/crosscheck90.cpp)
tests all 734 values allowed before the new bound. The last 124 rows
at period 2661120 disappear at period 34594560. The calculation
covers every $d>6$ under the displayed hypotheses. Combined with
the formal implication `ofProject90` this forces
$t\ge40320$ and $p>3^{32}$. **This last conclusion uses an external
finite computation.** The 844-pair theorem is independent of it.
The [method and reproduction steps](project/README_PROJECT90.md)
include the local conditions, the prime checks and the
[full row counts](project/crosscheck90.csv).

## 5. Reproduction and scope of verification

Use Lean 4.24.0 and Mathlib v4.24.0, with absolute search paths,
the Lean C toolchain on Linux and Python 3.9 or later.

The [standalone verifier](verifyBand90.sh) covers the general results
with no earlier project files. It rebuilds all eleven modules from
source in a fresh directory, checks example statements and audits
22 public theorems. Six depend on the native balance test.
The [standalone log](general.log) records the successful run.

    lake env bash /path/to/repo/stage90/verifyBand90.sh
    python3 /path/to/repo/stage90/check_balance90.py

The source generators are optional. To regenerate the four polynomial
files, run `python3 makeBand90.py` in this directory with SymPy
installed. That script imports `makeGrowth90.py` and runs both
generators. Lean checks the identities independently of the generators.

The [family verifier](verify90.sh) covers 26 modules, including seven
modules shared with the general proof. It checks the ordered group
sizes against the independently generated CSV. Unpack the
[stage 29 archive](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip)
and supply the directory containing Finitud850.lean.

    lake env bash /path/to/repo/stage90/verify90.sh /path/to/Residuo15_850
    python3 /path/to/repo/stage90/enumerate90.py > reproduced.csv
    diff -u /path/to/repo/stage90/pairs90.csv reproduced.csv

The default rebuilds earlier modules too. The [recorded family run](verification.log)
used `--reuse` with five workers, rebuilding the 26 current modules and
19 earlier dependencies and reusing 327 earlier objects. Of 53 public
theorems, 17 depend on `Lean.ofReduceBool` and `Lean.trustCompiler`.
The other reports list only standard axioms or none. The two verifiers
together cover all 30 Lean source files. Neither verifier imports any
results from the separate projective enumeration.

### Remaining question

The inequality quantifies the excess required for a match but gives
no incompatible upper bound for it. In particular a prime with a very
large increase can account for almost the entire required multiplier.
The complementary question is whether such large increases at one
position are compatible with the prime divisors of the other two
positions. Even when all the ratios of multiplicities are bounded by
five, section 1 leaves an intermediate range of heights.

Research carried out with OpenAI ChatGPT under the direction of Mateo
Cebrián Fraile. Independent mathematical review is pending.

