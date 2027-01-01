# Stage 87 — Exclusion of the cubic system by 2-adic interpolation

## Results

Let $p\ge5$ and $q\ge11$ be primes. Let $a,c\ge3$ and $b,d,r,t\ge1$
be integers with $6\mid b$. Write the system as

$$
   2^a p^b+1=3^r q,\qquad 2^c p^d+1=3^t q^u .
$$

**For $u=3$ this system has no solution.** The formal statement is
[Stage87.noCubic87](Close87.lean). It has no ordering assumption on
either pair of exponents and no additional size restriction on either
prime. [Stage87.exclude87](Exclusion87.lean) isolates the original goal
$d\ge630$.

There is a second conclusion. For **any odd $u\ge3$ divisible by 3**,
[Stage87.multiple87](Close87.lean) proves

$$
   d<b \quad\Longrightarrow\quad bu<1890.
$$

For $u>3$ this leaves **at most 181 pairs** $(b,u)$ in this orientation.
[Pairs87.lean](Pairs87.lean) proves membership, cardinality and absence of
duplicates. The list consists of $(6j,3m)$ with $m$ odd, $3\le m\le103$
and $1\le j\le\lfloor104/m\rfloor$. The [CSV](pairs87.csv) gives these
pairs explicitly. The count applies only to the two exponents. It gives
no existence claim for any listed pair.

This is a partial result on Erdős #850. In particular, the second result
does not exclude $d\ge b$ for $u>3$ or address odd exponents coprime to 3.

## 1. How the stage 86 ratio closes the requested region

The archived algebraic reduction gives $p^b<q$ and $\gcd(t,u)=1$.
For $u=3$, [stage 86](../stage86/README_ETAPA86.md) gives $d<b$,
$a<c$ and $b\ge630$. In the range $d\ge630$ it gives
$b>26666664d$. The integer comparison

$$
   p^{3b}<3^t q^3=2^c p^d+1
   \quad\Longrightarrow\quad p^{3b-d}\le2^c
$$

is exact. In fact $b\ge630$ and $17d\le b$ already suffice. They imply
$3b-d\ge50d$ and $3b-d\ge1850$. Since $p^{10}\ge5^{10}\ge2^{23}$,
we have $c\ge4255$. Now take $M=p^d$ in the following lemma.
This proves [large87](Cubic87.lean), hence
[lowerBranch87](Exclusion87.lean) by the stage 86 ratio.
The same comparison treats $d=1$.

## 2. A standalone inequality for cubic powers

[Stage87.cubic87](Cubic87.lean) proves that for natural numbers
$c,M,t,Q$ with $Q>0$ and $\gcd(t,3)=1$, the equation

$$
       2^c M+1=3^t Q^3
$$

is impossible in either of the following ranges.

| Lower bound on $c$ | Size of the remaining factor |
|---|---|
| $4200$ | $M^{50}\le2^c$ |
| $21000$ | $M^{22}\le2^c$ |

Neither $M$ nor $Q$ needs to be prime. This feature allows the use of
$Q=q^{u/3}$ later on. Write $t=3h+e$, $Y=3^h Q$. Then $e=1,2$ and
$Y^3\le2^c M$. The congruence for $e=1$ is $3Y^3\equiv1\bmod 2^c$.
For $e=2$, $x=-3Y$ satisfies $x^3\equiv-3\bmod 2^c$.

### Integer approximants

Use the [stage 38 polynomials](../research-snapshots/2026-12-31-stage38/Coeff38.lean)

$$
 J_n^\pm(U)=\sum_{j=0}^n
 \binom{n\pm1/3}{j}\binom{n\mp1/3}{n-j}U^j,
 \qquad
 D_n=3^{n+v_3(n!)},\qquad
 G_n=\prod_{\substack{\ell\ {\rm prime}\\ n<\ell,\ 2\ell<3n}}\ell .
$$

[Factor87](Factor87.lean) proves integrality of both polynomials

$$
   F_n^\pm(U)=\frac{D_n125^n}{G_n}J_n^\pm(U/125).
$$

Indeed the [stage 41 normalization](../research-snapshots/2026-12-31-stage41/Hom41.lean)
gives integral coefficients before division by $G_n$. For each prime
in the product, write $3z=1+k\ell$ with $0<z<\ell$. Then $k=1$ or $2$,
and both $z$ and $\ell-z$ are at most $n$. The stage 41 common divisor
criterion gives divisibility for both signs. Division is done in
$\mathbb Z[U]$ before the interpolation argument.

Set $A_n=F_n^+(-3)$ and $B_n=F_n^-(-3)$. Since $5^3+3=2^7$, the
[order $2n+1$ identity](../research-snapshots/2026-12-31-stage38/General38.lean)
gives $2^c\mid5A_n-xB_n$ when $7\le c\le14n+7$ and
$x^3\equiv-3\bmod 2^c$. In the inverse case $e=1$, use $x=-3Y^2$
and $Yx\equiv-1\bmod 2^c$. The resulting forms are

$$
   L_n=\begin{cases}
     5Y A_n+B_n & e=1,\\
     5 A_n+3Y B_n & e=2.
   \end{cases}
$$

They are divisible by $2^c$. Moreover
$5A_n B_{n+1}\ne5A_{n+1}B_n$ by the
[consecutive determinant](../research-snapshots/2026-12-31-stage38/Pair38.lean).
Consequently $L_n,L_{n+1}$ cannot both vanish.

### Controlling the ordinary absolute value

The cancellation at the negative argument matters. [Height87](Height87.lean)
proves a recurrence coefficient by coefficient. For either sign, put
$P_j=(125/128)^j J_j^\pm(-3/125)$ and $\xi=61/64$. For $j\ge1$,

$$
 9j(j+1)P_{j+1}-9j(2j+1)\xi P_j+(9j^2-1)P_{j-1}=0 .
$$

For $E(v,w)=v^2+w^2-2\xi vw$ the recurrence implies

$$
 j(j+2) E(P_{j+1},P_j)\le(j+1)^2 E(P_j,P_{j-1}).
$$

The initial values and induction give
$2(j+2)E(P_{j+1},P_j)\le j+1$ for $j\ge0$. Since $v^2\le16E(v,w)$,
this proves $|P_j|\le3$ for all $j$. Thus the unscaled evaluations
satisfy $|125^j J_j^\pm(-3/125)|\le 3\cdot128^j$.

The second ingredient is the uniform bound

$$
              \log G_n\ge n/5\qquad (n\ge300).
$$

* For $300\le n<100000$, [SmallPrime87](SmallPrime87.lean) covers the
  range with 35 certificates. For a block $l\le n\le h$ it suffices to
  exhibit distinct primes in $(h,\lfloor(3l-1)/2\rfloor]$. The kernel
  checks the positive gaps, endpoints, and coprimality with $B!$ where
  the upper endpoint is below $(B+1)^2$. This also proves primality.
* For $n\ge100000$, [Prime87](Prime87.lean) and [Sharp87](Sharp87.lean)
  prove $\log G_n\ge0.225n$. For the details write $\Pi(z)$ for the
  product of primes at most $z$ and use the Chebyshev quotient

$$
 T(j)=\frac{(30j)!\,j!}{(15j)!(10j)!(6j)!},\qquad
 m=\lfloor(3n-1)/60\rfloor,\quad s=\lceil n/30\rceil .
$$

Legendre's formula gives contributions of zero or one at each prime power,
with contribution one on $(5j,30j]$. For primes exceeding $\sqrt{30m}$
the terms in $(5s,30s]$ are covered by $T(s)$. Every remaining such
prime contributing to $T(m)$ lies below or at $5s$ or in the product
$G_n$. Bounding the small prime powers separately gives

$$
    T(m)\le T(s)\,\Pi(5s)\,G_n\,(30m)^{\lfloor\sqrt{30m}\rfloor}.
$$

Apply $\Pi(5s)\le T(v)\Pi(5v)$ for $v=\lceil s/6\rceil$, then repeat
with $z=\lceil v/6\rceil$. Use $\Pi(5z)\le4^{5z}$ and
$\log T(j)=Kj+\epsilon_j$ with

$$
 K=30\log30-15\log15-10\log10-6\log6\ge27.6,\qquad
 -3(\log(30j)+1)\le\epsilon_j\le2(\log(30j)+1).
$$

The error estimate used in Lean for $x=30m\ge149900$ is
$9(\log x+1)+\lfloor\sqrt x\rfloor\log x\le0.032x$.
This yields the stated large-degree bound with the floors retained.

### Comparing the two sizes

Since $v_3(n!)\le n/2$, [Budget87](Budget87.lean) gives for $n\ge300$

$$
   \max(|A_n|,|B_n|)\le\frac{3D_n128^n}{G_n}\le\exp(6.306n).
$$

Choose $n=\lfloor c/14\rfloor+1$. For $i=n,n+1$ we have
$300\le i$, $c\le14i+7$ and $14i\le c+28$. In either of the
two cases $(r_0,c_0)=(50,4200),(22,21000)$, use $M^{r_0}\le2^c$
and $c\ge c_0$. With natural logarithms,

$$
 \log(18Y)+6.306i
 \le 4+\frac{1+1/r_0}{3}c\log2 + 6.306(c/14+2)
 <c\log2 .
$$

Thus $|L_i|\le18Y\exp(6.306i)<2^c$. Divisibility forces both forms
to vanish, contradicting the determinant. [Forms87](Forms87.lean)
handles this argument including the possibility of a single zero form.
No approximation certificate or prime estimate is assumed in the
standalone theorem.

## 3. Treating the smaller exponents and odd multiples of three

Suppose $d<b$, $u=3m$ odd and $bu\ge1890$. Put $B=bm\ge630$,
$Q=q^m$, so $p^B<Q$. We have $\gcd(t,3)=1$ by the archived reduction.
If $t\le2u$, the gap $|t-u|\ge76$ forces $u\ge76$, so $m\ge17$.
Then $17d\le B$ and the comparison in section 1 applies with $B,Q$.
The case $d=1$ also satisfies $17d\le B$.

It remains to consider $t>2u$, $d>1$. The archived positive-core
reduction gives $d\equiv1,5\bmod6$, hence $d\ge5$. Put
$P=\log p$, $C=c\log2$ and $w=t\log3/P$.
[half87](Lower87.lean) gives $2d\le w$, using the archived bound
$p^d<3^{\lfloor(t-u)/2\rfloor}$. This implies

$$
     p^{2d+3B}<3^t Q^3=2^c p^d+1,\qquad
     p^{3B+d}\le2^c .
$$

When $w<6250$, [floor87](Lower87.lean) gives $p\ge40000$.
Indeed $p\mid t-u$ would imply $p^{6250}<3^t$. Otherwise the archived
valuation test excludes $p<40000$ for $d\ge5$. Thus $t\ge9w$ in this
range. Whenever $w<266$ we have in particular
$c\ge15(3B+d)>21000$.

| Range | Estimate used | Consequence |
|---|---|---|
| $w<160$ | $d\le79$ and $B\ge630$ | $22d\le3B+d$ |
| $160\le w<266$ | $14t\log3<C+dP$ | $23dP\le C$ |
| $266\le w<6250$ | $420t\log3<C+dP$ and $t\ge2394$ | $c\ge1400000$ and $50dP\le C$ |
| $6250\le w$ | $32w^3 t\log3<C+dP$ and $t\ge1.4w$ | $c\ge1400000$ and $50dP\le C$ |

The determinant estimates use [noPlan80](../stage80/Transfer80.lean).
[Medium87](Medium87.lean) supplies rational witnesses for the factor
14, [Plan87](Plan87.lean) for 420, and the last row uses
[reuse85](../stage85/SmallGrowth85.lean). These statements are applied
to the original primes $p,q$ and exponent $u$. Only the cubic
interpolation is applied to $Q=q^m$. Each row therefore gives one
of the two exclusions in section 2.

This proves $bu<1890$ when $d<b$. For $u=3$, the ordering and lower
bound from [residual86](../stage86/Direct86.lean) imply $d<b$ and
$bu\ge1890$. This closes the whole cubic system under the stated
hypotheses.

## 4. Verification

Use Lean 4.24.0, Mathlib v4.24.0, the Lean C toolchain on Linux and
Python 3.9 or later. Unpack the
[stage 29 archive](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip).
Pass the directory containing Finitud850.lean. Run in a Mathlib
environment with absolute search paths.

    lake env bash /path/to/repo/stage87/verify87.sh /path/to/Residuo15_850
    python3 /path/to/repo/stage87/check_small_prime87.py

The second command is an optional reproduction of the 35 certificates.
The [verifier](verify87.sh) defaults to rebuilding every local dependency
in a fresh directory. It separately checks the statements for the cubic
power, the $630$ cutoff, the full cubic exclusion, the product bound and
the pair count. It also checks equality of the CSV contents with the
Lean list. The [recorded run](verification.log) used `--reuse`
with six workers. It rebuilt all 14 new modules and 85 earlier modules,
including the required Padé sources and stages 85 and 86. It reused 187
older compiled dependencies.

Of the 53 public theorem reports, 51 use only standard Lean axioms
or none. These include the interpolation, the prime certificates, the
product bound, the pair list and the cubic exclusion given $b\ge630$
and $d<b$ in `finish87`. The two statements `exclude87` and
`noCubic87` also inherit `Lean.ofReduceBool` and `Lean.trustCompiler`
through the [stage 84 computational sieve](../stage84/README_ETAPA84.md)
used in stage 86. Stage 87 adds no native evaluation. Independent review
of the correspondence to the wider Erdős problem remains appropriate.

