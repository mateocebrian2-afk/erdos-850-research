# Two divisible positions force two distinct odd primes in the multiplier

23 December 2026 · Erdős problem #850 · Computer-assisted proof proposed for review

Let positive integers $x<y$ have the same prime divisors at each of offsets $0,1,2$.
Choose two distinct offsets $i,j$ such that $x+i\mid y+i$ and
$x+j\mid y+j$. Put

$$
 K=\frac{y-x}{\operatorname{lcm}(x+i,x+j)} .
$$

**Claim.** At least two **distinct odd primes** divide $K$. The earlier
[prime-power obstruction](TWO_DIVISIBILITY_THEOREM.md) gives two
distinct primes. The new step proves that $K$ cannot be $2^s p^h$ for any odd prime $p$ and positive
integers $s,h$. Neither start has an imposed height limit.

The earlier [dyadic extension](DYADIC_EXTENSION.md) restricted the
exponents of $p$ but left $s$ unbounded. Here we approximate an integer
square root modulo a power of $p$. Clearing its denominators bounds
the size of $p$ in terms of $s$. In the opposite direction we expand
the equation at the prime 2. A nonzero coefficient bounds $s$, and
there is only one possible odd residue at each subsequent precision.

For example, if the third lower entry is an even number with just one
odd prime divisor $p$, then $p$ must divide $K$ (it divides the gap and
neither chosen entry). This forces a further odd prime in $K$ outside
the third entry. This implication also covers the case when that entry
fails to divide its partner.

The argument concerns the displayed multiplier **for the chosen pair**.
It leaves multipliers with two or more odd primes and cases with fewer
than two divisibilities open. The analytic input and the finite
enumerations in earlier notes are dependencies. Independent review
of the combined proof is needed.

## 1. Inputs from the project

Write $z$ for the remaining lower entry. Use
[reciprocity](RECIPROCITY.md), the [dyadic reduction](DYADIC_REDUCTION.md),
[the case of four](FOUR_CLOSURE.md) and
[the dyadic extension, Sections 1–2](DYADIC_EXTENSION.md).
We need the following consequences, listed to specify the search
domain in full. The case $s=1$ is excluded by reciprocity, as is $s=2$
for the center. For $s\ge2$ in the remaining rows let $d=v_p(z)\ge1$,
$b=|h-d|$, $q=p^b$. In the remaining cases $b$ is positive and odd,
and $2^t$ below is a square with $t>0$ even.

* **Center** (the two endpoints divide, $s\ge3$). We have $z=2^s p^d$,
  $h>d$, $1\le d\le1259$, $3b\le2d+1$ and $v_2(p-1)=2s$.
  With $a=2s$, $R=2^a$, $n=2d+b$ the equation is
  $2^t=1-q+Rp^n$.
* **Adjacent pair.** Put $a=s$, $R=2^s$, $T=Rp^d$.
  Then $z=2T$, the other entries are $z+e,z+2e$ with $e=\pm1$,
  and $p\equiv R-1\bmod 2R$. We have $1\le d\le2999$.
  Set $W=(2T+e)(T+e)$.
  * **Gain** ($h>d$): $2^t=1+qW$, with $b\le5$ or $3b\le2d+5$.
  * **Loss** ($h<d$): $2^t=q+W$, with $e=-1$, $4\mid s$,
    $2\mid d$ and $b<d$.

The names gain and loss describe the sign of $h-d$. The adjacent computation below includes
$s=2,3,4,5$ anew. We use only Sections 1–3 of FOUR_CLOSURE and
Sections 1–2 of DYADIC_EXTENSION. This avoids the earlier finite computations specific to those four values. The noncritical cases of
DYADIC_REDUCTION still use its certificate and checker. The bounds on $d$ use
[Laurent, Corollary 2 and Table 1](https://doi.org/10.4064/aa133-4-3)
as applied in the linked notes. In particular the constant at $m=10$
for positive real logarithms is $25.2$.

## 2. A bound for the odd prime

Write $S=2^{t/2}$. For $k\ge0$ put

$$
 P_k(X)=\sum_{j=0}^k \binom{1/2}{j}X^j,\qquad D=4^k.
$$

To see that $D P_k$ has integer coefficients, observe that for
$1\le j\le k$ the coefficient
of $X^j$ is $(-1)^{j-1}2\,\mathrm{Cat}_{j-1}/4^j$ before clearing,
where $\mathrm{Cat}_i=\binom{2i}{i}/(i+1)$.
Also $P_k(X)^2\equiv1+X\bmod X^{k+1}$ over $\mathbb Z[1/2]$ and
$|P_k(\pm q)|\le q^k$ for $q\ge3$. For $k\ge1$ use that every
nonconstant coefficient has absolute value at most $1/2$ and sum
the geometric progression. The constant case is immediate.

In each row we choose a rational $P$ of denominator dividing $D$
with $P^2\equiv S^2\bmod p^m$ and $P$ a unit at $p$.
Since $p$ is odd exactly one of $D(S-P),D(S+P)$ is divisible by $p$,
and that one is divisible by $p^m$. Provided $|P|\ne S$ this gives

$$
 p^m\le D(S+|P|). \tag{1}
$$

### 2.1. Center

Take $k=\lfloor n/(2b)\rfloor$, $m=(k+1)b$, $P=P_k(-q)$.
Here $k\ge1$ and $m\le n$. As $n$ is odd,
$|P|\le q^k<p^{n/2}<S<2^s p^{n/2}$. Thus (1) gives

$$
 p^\Delta<2^B,\qquad \Delta=2m-n\ge1,\qquad B=a+4k+2.
$$

In particular $p<2^B$ and $a(\Delta-1)<4k+2$ since $p>R$.
To see that $t>a(n+1)$, use $p\ge R+1$, which gives
$R(p^n-R^n)\ge Rp^{n-1}>q$. Writing $p=1+Rw$ in the equation
modulo $R^2$ gives $bw\equiv1\bmod R$ and $w<2^{4k+2}$.
If $bw=1$, then $p=1+R$, $b=1$ and $2^t=R((1+R)^n-1)$
has valuation $2a$ because $n$ is odd, impossible.
Otherwise $R<bw$ and hence $a<4k+2+\lceil\log_2 b\rceil$.

### 2.2. Adjacent gain

Put $n=2d+b$, $k=\lfloor n/(2b)\rfloor$,
$m=\min((k+1)b,d+b)$ and $P=P_k(q)$.
The error term $q(W-1)$ is divisible by $p^{d+b}$.
As $T\ge12$ we have $T^2<W$ and $1+qW<4qT^2$.
Thus $|P|\le q^k<p^{n/2}<S<2R p^{n/2}$.
Inequality (1) gives

$$
 p^\Delta<2^B,\qquad \Delta=\min(2(k+1)b-n,b)\ge1,\qquad B=2s+4k+4 .
$$

So $p<2^B$ and $(s-1)\Delta<B$ since $p\ge 2^s-1$.
If this last inequality fails it also fails for all larger $s$,
as failure is possible only for $\Delta>2$.

### 2.3. Adjacent loss

Put $k=\lfloor d/b\rfloor\ge1$, $m=d+1$ and
$P=P_k(q)-3T/2$. This time $P^2\equiv1+q-3T\bmod p^{d+1}$
since $P_k(q)\equiv1\bmod p$, and the same holds for $S^2$.
Here $q^k\le T/R\le T/16$ and $T<S<\sqrt2\,T$ by
$S^2=2T^2-3T+1+q$ with $q<T$. Thus
$2T>|P|\ge(23/16)T>S$. From (1),

$$
 p<4DR=2^B,\qquad B=s+2k+2 .
$$

Write $p=-1+Rw$, so $w\le4D$. Modulo $R^2$ the equation gives
$bw\equiv3\bmod R$ since $d$ is even. If $bw\ne3$, then
$R<bw\le4Db$. Otherwise $(b,w)=(1,3)$ or $(3,1)$.
Modulo $R^3$ the coefficient of $R^2$ after substitution is
$2+3dw-\binom b2 w^2$, respectively $2+9d$ or $3d-1$.
It is positive and below $2^{16}$, and $R$ divides it since
$t\ge3s$ by $S>T$ and $p>2^{s-1}$. In all cases it suffices to keep
$s\le\max(16,2k+3+\lceil\log_2 b\rceil)$.

## 3. Bounding the power of two by a series coefficient

This step makes the gain case finite even for $\Delta=1$. It also
shortens the other two checks. All series below are formal at zero
with constant term one, and their coefficients have odd denominators.

Write $X=p$ at the center and $X=-p$ for an adjacent pair. Define
$Z=\pm R$, a positive integer $v$ and a function $\Phi$ by the table.

| Row | $Z$ | $v$ | $\Phi(U)$ |
|---|---|---:|---|
| Center | $R$ | $2d$ | $(1-U)^{-1}$ |
| Gain | $-e(-1)^d R$ | $d$ | $((1-U)(1-2U))^{-1}$ |
| Loss | $-R$ | $d$ | $(1+U)(1+2U)$ |

In all three rows the equation reduced modulo $2^t$ becomes

$$
 X^b\equiv\Phi(Z X^v)\pmod{2^t}. \tag{2}
$$

For the center, move the term $Rp^{2d+b}$ to the same side as $p^b$.
For gain use $W=(1+eT)(1+2eT)$. For loss use even $d$ and $e=-1$.
All denominators are odd. After clearing, the derivative in $X$
is odd at every odd $X$ since $b$ is odd and $Z$ is even.
There is just one odd solution at each precision, by lifting one bit
at a time. Adding $2^l$ to a root modulo $2^l$ flips the next bit of
the polynomial for $l\ge1$.

Write $F=1+\sum_{j\ge1}c_j Z^j$ for the formal solution
$F^b=\Phi(Z F^v)$. For $H=\lceil\log_2(32(v+b+1)b^2)\rceil$ we have

$$
 b^{2j-1} c_j\in\mathbb Z,\qquad 0<c_j\le (32(v+b+1))^j.
 \tag{3}
$$

**Denominators.** Compare coefficients at $j$. On the left the linear
term is $bc_j$. Products of at least two positive-index coefficients
of total index $j$ have denominator dividing $b^{2j-2}$ by induction.
The right side uses integer coefficients of $\Phi$ and indices adding
to at most $j-1$, with the same bound. Division by $b$ proves the claim.

**Size and sign.** For $U=ZF^v$ one has
$U=Z\Phi(U)^{v/b}$ and $F=\Phi(U)^{1/b}$.
Lagrange inversion gives

$$
 c_j=\frac1{1+vj}[u^j]\Phi(u)^{(1+vj)/b}.
$$

Indeed the derivative form of inversion gives
$[u^{j-1}](\Phi^{1/b})'\Phi^{vj/b}/j$, which yields the formula
by differentiating $\Phi^{(1+vj)/b}$. For loss $d>b$, so the exponent
$A=(1+vj)/b$ exceeds $j$ and all coefficients needed are positive.
For the inverse factors positivity holds directly. In all cases the
coefficient is at most that of $(1-2u)^{-2A}$ since at the required
degrees $\binom{A}{r}\le (A)_r/r!$ for the rising factorial $(A)_r$.
This upper bound is at most $(2e_0(2A+j)/j)^j$ by
$j!\ge(j/e_0)^j$, where $e_0=\exp(1)$. This proves (3).

**Exclusion rule.** Put $l=\lceil\log_2 b\rceil$. If an integer $j\ge3$
satisfies

$$
 Hj\le a-3,\qquad B+2<j(a-2l),\qquad (j+1)a\le t, \tag{4}
$$

there is no solution. Indeed by (2), truncation and uniqueness,

$$
 b^{2j}X\equiv\sum_{r=0}^j b^{2j}c_r Z^r \pmod{R^{j+1}},
 \qquad c_0=1.
$$

All coefficients on the right are positive integers at most
$2^{Hj}\le R/8$. The leading term has magnitude at least $R^j$.
The earlier terms together have magnitude at most
$(R/8)(R^j-1)/(R-1)<R^j/4$, even with either sign of $Z$.
The whole sum therefore has magnitude between $3R^j/4$ and
$R^{j+1}/4$. But $|b^{2j}X|<2^{2jl+B}<R^j/4$.
The difference cannot be a multiple of $R^{j+1}$.

At the center use $j=\min(n,\lfloor(a-3)/H\rfloor)$, since
$t>a(n+1)$. For adjacent pairs use the first $s\ge3$ in the progression
where $j=\lfloor(s-3)/H\rfloor\ge3$ and the middle inequality holds.
The same $j$ then works for all larger $s$ since $B$ has slope at
most 2. Here is a check on the last inequality, independent of any
large-exponent computation. Put $j_0=\max(3,d+1)$. By the first
permitted $s$ at or above $j_0 H+3$, the middle inequality must hold
for $j_0$. Indeed $k\le d$, $B\le2s+4d+4$ and
$(j_0-2)(j_0H+3)>4d+6+2j_0 l$ since $H\ge 6+2l$ and
$H\ge7$ (or check directly at $d=1,2$).
The step in $s$ is 1 or 4, smaller than $H$, so the first successful
$j$ is at most $j_0$. At any such success $s\ge3H+3$ and
$t>2s+2d(s-1)$ by $S>T$. This suffices for $d\ge2$.
For $d=1$ only gain occurs, and $2^t>qT^2$ gives $t>5s-3$.
Thus (4) applies. In particular the stopping rule is finite.

## 4. Integer verification

For each remaining tuple let $f(P)$ be the right side for $2^t$ in
Section 1 with $p$ replaced by $P$. It has odd derivative at odd
arguments. The unique odd residue solving $f(P)\equiv0\bmod 2^a$
is $1$ at the center and $-1$ for an adjacent pair. Use the following
precision $m_0$.

* At the center take $\min(B+32,a(n+1))$.
* For adjacent pairs with $s\ge3$ take $\min(B+32,2s+2d(s-1))$.

Both are at most $t$. To pass from $u$ correct bits to $v_0\le2u$
use the ordinary Newton step $P-f(P)/f'(P)$ modulo $2^{v_0}$.
The implementations invert $P f'(P)$ and multiply the correction by
$P$, which is a unit. The quadratic remainder vanishes at this
precision. Each final odd residue is checked by direct substitution.
Try **every** representative $3\le P<2^B$, including extensions when
$m_0<B$. The tests even allow composite representatives.

For adjacent gain with $s\ge3$ and $b=1$ the additional inexpensive check is
$2^{m_1}\mid f(P)$, where
$m_1=\min(2B,2s+2d\lfloor\log_2 P\rfloor)$.
This follows again from $S>T$. Finally compute the integer $f(P)$
and check whether it has exactly one set bit. A run stops with an
error on any power of two. All precision and size decisions use
integer arithmetic.

For the additional check at $s=2$, only gain is possible.
Here $p\equiv3\bmod 8$, so either $p=3$ or $p\ge11$. First try $p=3$
using $t>4+2d+b$ and testing at most 64 bits before an exact check.
For $p\ge11$ use $m_0=\min(B+32,4+3(2d+b))$ because
$2^t>T^2q=16p^{2d+b}$. Only the Section 2 gap test is used to
discard exponent pairs here. In this routine the exact evaluation
uses moduli large enough for the respective $P^b$ and $P^d$ intermediate
power calculations, with no reduction on their final combination.

## 5. Counts and scope

Each row below represents a choice of integer parameters. A single
row may account for many starting values $x$. For the adjacent gain branch the two signs are separate rows.
The center count first drops from 2,288,444 tuples after the bounds
of Section 2 to 457,397 after the series rule.

| Branch | Rows tested by the programs | Largest $s$ tested | Survivors |
|---|---:|---:|---:|
| Center | 457,397 | 154 | 0 |
| Adjacent loss | 5,972,253 | 332 | 0 |
| Adjacent gain, $s=2$ | 349,954 | 2 | 0 |
| Adjacent gain, $s\ge3$ | 10,762,734 | 478 | 0 |

Together these exhaust the cases of Section 1. This gives the proposed
exclusion for every $2^s p^h$ and hence the stated odd-prime conclusion
by the earlier prime-power obstruction. For example, an even $K$ would
have at least three distinct primes in total. The proof does not rule
out an odd $K$ supported on two odd primes.

The [C++ output](dyadic_closure.log) records the exact integer checks.
[Python controls](audit_dyadic.py) compute the main row counts by
minimizing linear thresholds over the index $j$, compare the series
coefficients with bit-by-bit lifts in 657 small cases and check 702
truncated square roots. See [output](audit_dyadic.log).
These controls do not repeat the millions of large residue calculations.
The $s=2$ check has its own loop and is outside the Python totals.

### Reproduce

From the repository root use Bash, a 64-bit Linux system with GNU C++17,
GMP and Python 3.10+ with assertions enabled. OpenMP is optional. The
unit difference in the last run uses the longest integers. Standard
error carries progress messages. No floating point tests are used.

~~~bash
set -eo pipefail
python3 dyadic_check.py | diff -u dyadic_check.log -
python3 audit_dyadic.py | diff -u audit_dyadic.log -
export OMP_NUM_THREADS=4
tmp=$(mktemp -d)
for name in center_check verify_four adjacent_check
do
  g++ -O3 -std=c++17 -fopenmp "$name.cpp" -lgmpxx -lgmp -o "$tmp/$name"
done
g++ -O3 -std=c++17 -fopenmp -DUNIT_GAP adjacent_check.cpp -lgmpxx -lgmp -o "$tmp/unit"
{
  "$tmp/center_check"
  "$tmp/verify_four"
  "$tmp/adjacent_check" 1 1 2999
  "$tmp/adjacent_check" 0 101 2001
  "$tmp/adjacent_check" 0 21 99
  "$tmp/adjacent_check" 0 9 19
  "$tmp/adjacent_check" 0 5 7
  "$tmp/adjacent_check" 0 3 3
  "$tmp/unit" 0 1 1
} > "$tmp/results"
diff -u dyadic_closure.log "$tmp/results"
~~~

The [center](center_check.cpp) and [adjacent](adjacent_check.cpp)
programs use separate lifting routines. The latter shares
[its evaluation and lift](dyadic_lift.hpp) with the
[separate check at four](verify_four.cpp). The Python audit uses
exact fractions and does not import any of these routines.

Prepared with ChatGPT (Codex) for Luis Cebrian Fraile, continuing
Mateo Cebrián Fraile's dyadic reductions. No independent peer review.
Erdős #850 remains open.
