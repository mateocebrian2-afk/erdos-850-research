# Stage 89 — An absolute bound on the exponent of p in the second equation

Let $p\ge5$ and $q\ge11$ be primes, $a,c\ge3$, $b,d,t,r\ge1$
and $u\ge3$ natural numbers. Assume $6\mid b$, $u$ odd and

$$
 2^a p^b+1=3^r q,\qquad 2^c p^d+1=3^t q^u .
$$

## Results

**Suppose $t>2u$ and $3\mid u$.** Then
[Stage89.finite89](Close89.lean) gives

$$
 9\le u<4410,\qquad b<d,\qquad b\le498,\qquad bu<26460,
 \qquad \log d<54 .
$$

In particular $d<283100000000000000000000$. The pair $(b,u)$ must
belong to an explicit [list of 2,213 distinct pairs](pairs89.csv).
No upper bound on $p$ or $q$ is assumed. The list is a necessary
condition. It includes pairs that further tests may exclude. It
concerns $b<d$, whereas the 181 pairs in [stage 88](../stage88/README_ETAPA88.md)
concerned $d<b$.

The proof has two parts.

* [Stage89.box89](Box89.lean) assumes $b<d$, $u\ge9$ and the archived
  family conditions, which include $t>2u$ and $d\ge5$. It proves all
  five inequalities even without $3\mid u$. Here $d\ge5$ follows from
  $b\ge6$ and $b<d$. [Stage89.projection89](Pairs89.lean) adds the
  list for $3\mid u,\ u>3$. These proofs use only standard Lean axioms.
* [Stage88.orientation88](../stage88/Close88.lean) supplies $u\ge9$
  and $b<d$ when $3\mid u$. The combined theorem inherits native
  evaluation from that earlier sieve.

This resolves the size question in this branch. It leaves the
existence of solutions inside the finite exponent projection open.
There is no bound here on the full tuple, and this work does not
resolve Erdős #850.

## 1. Why the exponent u can vary

Write $P=\log p$, $L=\log d$, $h=\lceil L\rceil$ and
$w=t\log 3/P$. All logarithms are natural. We first treat
$c<a$ and $p>970000000000000$. In this orientation the archived
reduction gives $r=1$, $2^c\le4(t-u)$ and $(u+2)b<d$. Put

$$
 X=2^ap^b,\quad Y=2^c p^d,\quad T=t-u,\quad M=d-bu,\quad E=au-c .
$$

The equations give $3^T(X+1)^u=Y+1$. Consequently

$$
 0<\Lambda=\log Y-\log(3^T X^u)
   =MP-E\log 2-T\log 3< u/X.
$$

The cubic extraction in [stage 85](../stage85/Gap85.lean) required
$\Lambda<\exp(-0.3dP)$. The exponent available in general is of order
$dP/u$. To accommodate this, [Narrow89](InvBase89.lean) uses the test

$$
 0<\Lambda<\exp(-2000000000\,h^6P).
$$

[noNarrow89](InvClose89.lean) rules out this test together with
$P>30000000$, $45.97<L<0.83P$, $0.99d\le M\le d$,
$E\log 2\le dP$ and $T\le(L+4)^2P$ for positive integer parameters
and prime $p$.

### Changes to the interpolation proof

The integer determinant and low-rank approximation are the ones
used in [stage 86](../stage86/README_ETAPA86.md). Two changes are
needed to make their comparison work at the new precision.

1. For $g=\gcd(M,E,T)$, [InvGrid89](InvGrid89.lean) proves
   $200(1000h)^2g<M$. Otherwise apply the integer separation bound to
   $A=p^{M/g}$ and $B=2^{E/g}3^{T/g}$. The inequality
   $\log A-\log B\ge 1/A$ contradicts the new test. This relative
   estimate keeps the layers of the interpolation grid distinct.
2. Both constructions need perturbations at most $\exp(-3J)$.
   In the [plane construction](InvEntry89.lean) the cutoff satisfies
   $J\le200000001h^6P$. In the [line construction](InvTwoEntry89.lean)
   the bound on $3J$ is at most $(3/4)1001000000000h^4P$.
   Since $h\ge46$, the new precision covers both.

If there is no short relation between $E,T$ modulo $M$, the
[plane argument](InvPlane89.lean) produces two incompatible
determinant bounds. This forces a short relation. [InvBases89](InvBases89.lean)
then supplies the signed bases for [InvLine89](InvLine89.lean),
which reaches the same contradiction.

## 2. Deriving the absolute bound for large p

[Threshold89](Threshold89.lean) combines the following inputs.

* [Product79](../stage79/Product79.lean) gives $bu<5.48w$, improved
  to $bu<4.65w$ for $b\ge12$ and $bu<4.014w$ for $b\ge500$.
* [growth80](../stage80/Infinite80.lean) gives $d>\exp(\sqrt w-4)$
  when $w\ge1296$. When $L\ge46$, both ranges therefore give
  $w<(L+4)^2$. In particular $u\le(L+4)^2$ since $b\ge6$.
* [variableAll79](../stage79/Variable79.lean) gives
  $d<25ut\max(29,\log(dP))^2$. If $P\le30000000$ and $L\ge46$,
  then $t\le30000000(L+4)^2$ and $\log P\le18$. We would obtain
  $d<750000000(L+18)^6<\exp L=d$.

Hence $P>30000000$ when $L\ge46$. The remaining prime comparison
$L<0.83P$ is [gap79](../stage79/Degree79.lean). The inequality
$1000000(L+4)^2<d$ gives $M\ge0.99d$. The other two size constraints
follow from positivity of $\Lambda$ and $T\le t\le(L+4)^2P$.

Now suppose $L\ge54$. [Power89](Power89.lean) proves

$$
 2100000000\,h^6u
 \le 2100000000(L+4)^8 < \exp L=d .
$$

For the second inequality, check the endpoint at $L=54$ using
$e>2.71828$. For $L\ge n$ and $n+C\ge k>0$ the elementary bound
$L+C\le(n+C)\exp((L-n)/k)$ propagates an endpoint estimate for
$(L+C)^k$ to the entire half-line.

With $\ell=\log X/P$, [degreeByHeight78](../stage78/Upper78.lean)
gives $d<10000+(1+10^{-9})u\ell$. It follows that
$\ell>2050000000h^6$. Since $\log u\le\log d<0.83P$,

$$
 \log\Lambda < \log u-\ell P < -2000000000h^6P.
$$

This supplies the last hypothesis of the impossible configuration.
See [extract89](Extract89.lean) and [large89](Large89.lean).
The bound is uniform in $u$ and uses no external linear forms estimate.

### Restricting b

For a fixed $u\le U$, it suffices to find an integer $n\ge46$ with

$$
 2100000000 U(n+1)^6 < 2.71828^n .
$$

The same proof gives $L<n$ and $w<(n+4)^2$. Assume $b\ge500$
and $u\ge9$. Initially $w<3364$ gives $bu<13504$, so $u\le27$.
Use $n=49$ to get $w<2809$ and hence $u\le22$. Use $n=48$
to get $w<2704$.

The lower estimate [five89](InvFive89.lean) gives $5.41b<w$,
a contradiction. Here is how it works. If $w\le5.41b$, then
$bu<4.014w$ implies $u\le21$. The [stage 81 folding](../stage81/Fold81.lean)
supplies $x,z,s$ with $u\log|x|\le dP$ and
$2\log|z|\le5.41bP$. Use the [five columns](InvSlots89.lean)
$x^i z^j$ with $0\le i\le4$ and $0\le j\le m=\lfloor d/(5b)\rfloor+1$.
Coprimality of $s,u$ separates their indices. The depth
$d\ge2000b$ gives $5mb\ge d$, $mb\le0.201d$ and $K=21m+84\le d/100$.
The monomial height is at most
$(4/9+0.201\cdot5.41/2)dP<0.989dP$.
Using $\log K\le P$ and $\log2\le0.021P$, the coefficient cost is
at most $1.021KP$. The sum is below $dP$, contradicting the
divisibility and nonvanishing estimate. [Wide89](Wide89.lean)
combines the two bounds.

## 3. Smaller primes and the other binary orientation

### The case $c<a$ and $p\le3^{32}$

The overlap with the large-prime range is intentional.
Set $T_0=\max(t,300)$ and $Z=\max(29,\log(dP))$.
[SmVar89](SmVar89.lean) gives $d<25uT_0Z^2$, including $t<300$.
Because $t\le32w$ and $2u<t$, the range $w\ge6250$ would imply

$$
 (32w^3-1)w < d < 12800Z^2 w^2.
$$

[SmHeight89](SmHeight89.lean) rules this out by comparing the
exponential in $Z$ with $Z^4$. Thus $w<6250$, $t<200000$, $Z<39$.
Four [rational determinant plans](SmPlan89.lean) bring this down to
$w<1260$. In the first interval $1260\le w\le1400$, use separate
plans for $t\le16w$ and $t\ge16w$. The other two intervals end at
$1800$ and $6250$. [Small89](Small89.lean) gives $d<31000000000000$.

Now [SmInput89](SmInput89.lean) yields $p\ge40000$, $P\ge10.5$
and $d<p^3$. The [rectangular estimates](SmProduct89.lean) use
$\log d\le3P$ and give these five upper bounds for $bu/w$.

| Minimum $b$ | 6 | 12 | 18 | 30 | 60 |
|---|---:|---:|---:|---:|---:|
| Upper bound | 21 | 7.5 | 6 | 5 | 4.5 |

It follows that $bu<26460$, $u<4410$ and $d<6800000000000$ by
[SmCut89](SmCut89.lean). If $b\ge420$ then $840\le w<1260$
and $u\le14$. The last [rational plan](Wide89.lean) gives
$18000000w<d$ while $d<38025ut\le38025\cdot14\cdot32w$.
Thus $b<420$.

### The case $a\le c$ and $b<d$

[DirStrip89](DirStrip89.lean) gives $p\ge40000$ and $t<2p$.
Write $z=\log q/P$. We have $b<z<b+2$ and $2b<w$.
For $(2^c)^2\le3^tq^u$ and $u\ge15$, the adapted
[Padé argument](DirPade89.lean) gives $ub<5w$.
In the complementary height range, the direct small-$c$ comparison
or the archived binary estimate gives $w+uz<3216$ or
$u<76,\ d<38(b+2)$. These alternatives and $u<15$ all contradict
$420w<w+uz$ if $w\ge266$. Hence $w<266$ and
[Direct89](Direct89.lean) gives $b\le132,\ d<5092,\ u\le535$
and $bu\le9900$. This proof of upper bounds does not invoke the
larger archived finite sieve for the increasing orientation.

## 4. Exact list and verification

For $b\ge12$ the large-prime estimate $bu<4.65w$ yields the
[integer cutoffs](Budget89.lean) below. Each row uses the smallest
applicable threshold in the table. The other two cases have stronger
uniform bounds on $bu$ than the cutoffs below.

| $u$ at most | $n$ with $\log d<n$ in the large-prime inverse case | Strict upper bound on $bu$ |
|---:|---:|---:|
| 10 | 47 | 12095 |
| 24 | 48 | 12574 |
| 58 | 49 | 13062 |
| 140 | 50 | 13560 |
| 339 | 51 | 14067 |
| 823 | 52 | 14583 |
| 1999 | 53 | 15108 |
| Any | 54 | 15643 |

Take $u=6i+9$ for $0\le i<734$ and $b=6m$ for $1\le m\le83$.
Use $bu<26460$ when $m=1$ and the table otherwise. [Pairs89](Pairs89.lean)
proves membership, the count 2,213 and absence of duplicate pairs.
[enumerate89.py](enumerate89.py) recomputes the thresholds by exact
integer comparisons and reproduces the [CSV](pairs89.csv). The verifier
checks the CSV order and verifies all 734 group sizes in Lean.

Use Lean 4.24.0, Mathlib v4.24.0, the Lean C toolchain on Linux and
Python 3.9 or later. Unpack the
[stage 29 archive](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip).
Use the directory containing Finitud850.lean. Run in a Mathlib
environment with absolute search paths.

    lake env bash /path/to/repo/stage89/verify89.sh /path/to/Residuo15_850
    python3 /path/to/repo/stage89/enumerate89.py > reproduced.csv
    diff -u /path/to/repo/stage89/pairs89.csv reproduced.csv

The [verifier](verify89.sh) rebuilds local modules in a fresh directory
by default. The [recorded run](verification.log) used `--reuse`
and five workers. It rebuilt all 33 new modules and 50 dependencies,
including the stage 88 sieve used here, and reused 265 earlier objects.
Of the 73 public theorem reports, 72 use standard axioms or none.
Only `finite89` also uses `Lean.ofReduceBool` and `Lean.trustCompiler`
through the earlier exclusions. Stage 89 adds no native evaluation
and assumes no external logarithmic forms estimate.

