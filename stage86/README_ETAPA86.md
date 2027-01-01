# Stage 86 — Strict ordering of both cubic exponent pairs in Lean

[Direct86.lean](Direct86.lean) proves the following implication. Let $p,q$
be primes with $p\ge5$ and $q\ge11$. Suppose $a,c\ge3$ and
$b,d,r,t\ge1$ are integers with $6\mid b$. Then

$$
 \left.\begin{aligned}
   2^a p^b+1&=3^r q,\\
   2^c p^d+1&=3^t q^3
 \end{aligned}\right\}\quad\Longrightarrow\quad
 \boxed{a<c,\quad d<b,\quad b\ge630,\quad
 (d<630\ \text{or}\ b>26666664d).}
$$

This is **Stage86.residual86**. It covers $d=1$ and has no ordering
assumption on $b,d$. In particular the implication applies to every
positive multiple of six, independently of the size of either prime.
It leaves the strict lower branch subject to the displayed restrictions.
The existence of a solution in that branch and the full Erdős problem
remain open in this investigation.

[Stage86.cubic86](Close86.lean) first gives $a\le c$ by proving the
missing interpolation theorem. The extra step to $a<c$ and the ratio
bound is in section 4 below.

## What changed since stage 85

[Stage 85](../stage85/README_ETAPA85.md) reduced $c<a$ to a small
positive linear form and isolated the missing construction as
[Stage85.Construction85](../stage85/Close85.lean).
**Stage86.construction86** proves that exact proposition. The
alternative assumptions on Matveev's theorem and on absolute height
estimates play no role in this proof.

There is also a separate arithmetic conclusion, **Stage86.noNarrow86**.
Put $P=\log p$ and $L=\log d$. For a prime $p$ and positive integers
$d,M,E,T$, assume

$$
 P>30000000,\quad 45.97<L<0.83P,\quad 0.99d\le M\le d,
 \quad E\log 2\le dP,\quad T\le (L+4)^2P.
$$

Then the following lower bound holds whenever $\Lambda$ is positive.

$$
 \Lambda=MP-E\log 2-T\log 3\quad\Longrightarrow\quad
 \Lambda\ge \exp(-0.3dP).
$$

The formal statement rules out the simultaneous strict upper bound and
positivity in [Narrow85](../stage85/Gap85.lean). The stage 85 reduction
uses $M=d-3b$, $E=3a-c$, $T=t-3$ and supplies both strict inequalities
if $c<a$. This is where the earlier computational sieve enters.

## 1. The two-variable interpolation argument

Let $h=\lceil L\rceil$. Split according to the existence of integers
$\alpha,\beta,\gamma$ satisfying

$$
 \alpha E+\beta T=\gamma M,\qquad
 0<\max(|\alpha|,|\beta|)\le1000h.
$$

This uses the larger of the two thresholds in the stage 85 notes.
The no-relation case is [long86](Long86.lean).
[Params86](Params86.lean) supplies the sizes

$$
 K=\left\lceil 200000000 h^5P\right\rceil,\quad
 I=\left\lceil K/(300h)\right\rceil,\quad V=100000h^2,\quad W=4h^2.
$$

Put $G=\{(Mr+Ev,Ms+Tv):0\le r,s<I,\ 0\le v<V\}$ over the prime
field. The bounds give $|G|=I^2V>K^2$ and $K<p$.
[interpolate86](Interp86.lean) proves that a polynomial of total
degree below $K$ vanishing on $G+G$ is zero. Here is the proof used
in Lean, including the changes to the earlier [paper argument](../stage85/THREE85.md).

1. **Bézout bound.** For an irreducible $g$ and $g\nmid f$, the
   common zeros in any finite set have cardinality at most
   $\deg g\,\deg f$. [Dim86](Dim86.lean) counts the monomials up to
   degree $D$ and constructs polynomials separating any $n$ points
   when $D\ge n$. [Bezout86](Bezout86.lean) uses
   $D=\deg g+\deg f+n$ and the map $(u,v)\mapsto gu-fv$. Its image
   lies in the evaluation kernel, and its own kernel lies in the
   image of $w\mapsto(fw,gw)$ for $\deg w\le n$. Rank-nullity gives
   the bound.
2. **A common factor by counting.** If $f\ne0$ vanishes on $G+G$,
   it vanishes on $G$ because $0\in G$. [Heavy86](Heavy86.lean)
   selects an irreducible factor $g$ with more than $K\deg g$ zeros
   in $G$. Every translate $f(\,\cdot+z)$ for $z\in G$ vanishes
   there, so [Bézout forces divisibility](Common86.lean) by $g$.
   The same counting lemma selects an irreducible factor $q_0$ of
   $f$ for which $g$ divides $q_0(\,\cdot+z)$ for more than $|G|/K$
   values of $z$. This avoids the auxiliary linear combination.
3. **A line.** The selected translates are irreducible by
   [Translate86](Translate86.lean), so they are associates of $g$.
   Their translation differences preserve its zero set. This set
   is nonempty and proper since $\deg g<p$.
   [Orbit86](Orbit86.lean) shows that two independent differences
   would carry a zero to every point. Thus the selected $z$ lie
   on one affine line.
4. **A short relation by counting boxes.** Let $S$ index the points
   on this line. We have $300h|S|\ge IV$. Choose a shortest nonzero
   difference $(u,v)$ in the first two indices at a common level,
   in the maximum norm $B$. Project onto its larger coordinate, say
   $r$. Group the indices by
   $(\lfloor r/B\rfloor,\lfloor v_{\rm level}B/(1000h)\rfloor)$.
   There are fewer than $|S|$ boxes. For a collision the level
   difference $z$ has $|z|B<1000h$. The line determinant lifts to an
   integer equality since its absolute value is at most
   $2MI^2+1000h(E+T)<p$. If $z=0$, proportionality contradicts
   minimality of $B$. Otherwise the determinant gives the required
   relation, with coefficients $-zv,zu$. [Dense86](Dense86.lean)
   handles both choices of projection.

For each block we now translate the node set by $(2VkE,2VkT)$ and
**select a minor afresh**. This permits independent choices of columns
in different blocks. [Minor86](Minor86.lean) establishes full row rank
for the binomial evaluation matrix. [Pick86](Pick86.lean) supplies
$K(K+1)/2$ columns for each $0\le k<W$ with levels in $[2Vk,2V(k+1))$.
[BuildPlane86](BuildPlane86.lean) assembles the two records on the
same integer matrix using [Plane86](Plane86.lean), [Size86](Size86.lean)
and [Entry86](Entry86.lean).

## 2. Short relations and two rational bases

For a relation let $H=1000h$. [Short86](Short86.lean) and
[Ratio86](Ratio86.lean) construct the data in [Bases86](Bases86.lean).
If $\alpha\ne0$, put $j=|\alpha|$, $\eta=\operatorname{sgn}\alpha$ and

$$
 S=T,\qquad X=p^j 2^{-\eta\gamma},\qquad Y=3^j2^{-\eta\beta}.
$$

If $\alpha=0$, put $j=|\beta|$, $\eta=\operatorname{sgn}\beta$ and use
$S=E,\ X=p^j3^{-\eta\gamma},\ Y=2^j$. The signed exponents are
split into nonnegative numerator and denominator exponents. The formulas
preserve

$$
 \log X=\frac{S}{M}\log Y+\frac{j\Lambda}{M}.
$$

Coprimality of each numerator with its denominator is unnecessary.
One needs only the indicated power of $p$ in $X$ and that all remaining
factors are units modulo $p$. [Ratios86](Ratios86.lean) uses the weaker,
sufficient bound $T\le10^{-5}MP$ in place of $10^{-8}MP$ in
[the earlier notes](../stage85/TWO85.md).

[TwoParams86](TwoParams86.lean) sets the sizes of the univariate
grid. [Line86](Line86.lean) constructs its blocks using the stage 85
separation and Vandermonde lemmas. [TwoEntry86](TwoEntry86.lean)
proves the exact entry identity and the required estimates, including
the shift of the evaluation center for $\log Y<0$.
[BuildLine86](BuildLine86.lean) combines the real and modular estimates.

## 3. Shared determinant estimates

Both branches use [Assemble86](Assemble86.lean) for the modular
nonvanishing argument. For the real estimate the new binomial
calculation avoids factorial asymptotics. If $z=2/d\le1$,
$i+j\le K$ and $4(X+Y)<dK$, then by the binomial theorem

$$
 z^K\binom Xi\binom Yj
 \le (1+z)^{X+Y}\le e^{z(X+Y)}
 \le e^{K/2}\le 2^K.
$$

This proves the required bound $d^K$. The one-variable case takes
$Y=j=0$. In each branch the real Taylor approximation has rank at
most $0.27N$ by [Span85](../stage85/Span85.lean). The stage 85
[singularity lemma](../stage85/Matrix85.lean) and
[block lemma](../stage85/Blocks85.lean) give opposite conclusions
about the determinant. The proof uses inequalities and finite-dimensional
linear algebra, with no numerical enumeration of the matrix entries.

## 4. Direct orientation and the ratio bound

Now assume $a\le c$ and let $m=\min(b,d)$.
[ratioDirect86](Direct86.lean) proves

$$
 m\ge630 \quad\Longrightarrow\quad 26666664m<b.
$$

Put $w=t\log3/\log p$. The archived reduction yields $p^{2m}\le3^t$
and $2^{a-2}\mid t-3$. Therefore $w\ge2m\ge1260$ and
$2^a\le4(t-3)<3^t$. Since $q\le2^ap^b$, the second equation gives

$$
 t\log3<c\log2+d\log p < 4t\log3+3b\log p.
$$

If $b\le26666664m$, the right side is at most
$40000000t\log3$. The following lower bounds both exceed it.

* When $w\ge6250$, $t\ge1.4w$ permits the
  [large determinant](../stage85/SmallGrowth85.lean) with factor
  $32w^3$ multiplying $t\log3$.
* For $1260\le w<6250$, divisibility $p\mid t-3$ would imply
  $p^{6250}<3^t$. Its failure, together with the valuation bound
  and the finite base test, gives $p\ge40000$. Thus $t\ge9w$ and
  [smallPlan85](../stage85/SmallPlan85.lean) gives factor $40000001$.

In both ranges the implication from a feasible determinant to the
height bound is [noPlan80](../stage80/Transfer80.lean). That lemma
does not require $c<a$. Assuming $b\le d$ would give $m=b\ge630$
by the [stage 84 sieve](../stage84/README_ETAPA84.md), contradicting
the ratio bound. This proves $d<b$. The archived positive-core lemma
then gives $a<c$. We can now put $m=d$ in the ratio bound, proving
the last disjunction. This argument also treats $a=c$.

## 5. Verification and trust

Use Lean 4.24.0, Mathlib v4.24.0, Python 3 and the Lean C toolchain
on Linux. Unpack [the stage 29 archive](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip).
Use the directory containing Finitud850.lean. Run the following in a
Mathlib environment with absolute search paths.

    lake env bash /path/to/repo/stage86/verify86.sh /path/to/Residuo15_850

The [verifier](verify86.sh) uses a fresh directory. It defaults to
rebuilding all project dependencies from their sources. The
[recorded run](verification.log) used `--reuse` with five workers.
It rebuilt the 27 new modules and 27 earlier modules, including all
17 dependencies from stage 85 used by this proof. It reused 187
compiled dependencies from earlier stages. The verifier checks a
separate statement of each cubic implication and the exact type
Stage85.Construction85 in addition to reporting the axioms.

Of 52 public theorems, 48 depend only on `propext`, `Classical.choice`
and `Quot.sound`. This includes the interpolation theorem, the
construction and the independent linear form estimate.
The four results `cubic86`, `direct86`, `strict86` and `residual86`
also depend on `Lean.ofReduceBool` and
`Lean.trustCompiler` via the earlier computational reduction.
See [stage 84](../stage84/README_ETAPA84.md) for the finite computations.
No new native evaluation is used in this stage.
