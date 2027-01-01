# Stage 85 — The inverse cubic orientation

For primes $p\ge5,\ q\ge11$ and natural exponents $a,c\ge3$,
$b,d,t,r\ge1$ with $6\mid b$, consider

$$
 2^a p^b+1=3^r q,\qquad 2^c p^d+1=3^t q^3.
$$

**Proposed conclusion on paper.** Every such pair satisfies $a\le c$.
The argument below uses the [stage 84 sieve](../stage84/README_ETAPA84.md)
and two interpolation determinants. It requires no additional lower bound
on $p$ or external estimate for linear forms in logarithms. The new
determinant construction requires review. This leaves the orientation
$a\le c$ and the general Erdős problem open in this investigation.

**Formal status.** Lean proves the reduction from the displayed system
and $c<a$ to [Narrow85](Gap85.lean) with no extra hypotheses. It also
proves several parts of the interpolation argument, including the two
rank bounds and the final determinant contradiction. In
[Close85.lean](Close85.lean), the conclusion for all positive exponents
has an explicit hypothesis, `Construction85`. Its proof in Lean remains
open. No computational check here establishes this hypothesis.

## 1. Removing the earlier threshold on p

Assume $c<a$. The archived algebraic reduction gives $r=1$ and
$t\ge79$. Since $d<b$ would force $a<c$, we have $d\ge b\ge6$.
Thus the more restrictive input of the earlier family lemmas holds
even if we started with just $d,t>0$. Stage 84 gives $b\ge630$.

Write $P=\log p$ and $w=t\log3/P$. The archived half-exponent
bound implies $w\ge2b\ge1260$. Suppose $p\le970000000000000$.
Then $1.4w\le t\le35w$. We can use $t\ge300$ and $P\ge1$ in the
[variable determinant](SmallVar85.lean) to obtain

$$
 d<75\max(29,\log(dP))^2t,\qquad d<2625w^2 .
$$

The [second bound](SmallGrowth85.lean) contradicts the following
lower estimates. The two comparisons use $2^c<3^t$, which follows
from the archived estimate $2^c\le4(t-3)$.

* For $w\ge6250$, the large determinant gives $(32w^3-1)w<d$.
* Otherwise $p\nmid t-3$, since divisibility would force $p^{6250}<3^t$.
  The valuation at $p$ and the archived finite base check give
  $p\ge40000$, hence $9w\le t$. The [two smaller determinant
  plans](SmallPlan85.lean) give $40000000w<d$.

This proves [small85](Small85.lean). Applying [inverse84](../stage84/Range84.lean)
and [valuations79](../stage79/Main79.lean) now gives, unconditionally
on this branch,

$$
 p>3^{30000000},\qquad v_p(3^{p-1}-1)=v_p(3^{t-3}-1)=b\ge630 .
$$

## 2. A larger lower bound for d

Let $T=t-3$ and $k=T/\gcd(T,p-1)$. The three columns from stage 81
admit a stronger cost estimate at $b\ge630$. In [triple85](Boost85.lean)
the length parameter satisfies $K\le1.591d/b\le d<p$. We can take
$\log K\le P$, so the extra cost is at most
$1.03KP\le(1.03\cdot1.591/630)dP<0.0035dP$.
This removes the absolute upper bound on $d$ used in the earlier version.
Taking $A=5026,C=1650,W=1.982,H=0.9965$ gives

$$
 w>3.964bk\ge2497.32,\qquad 10^6w<d,\qquad
 45.97<\log d,\qquad w<(\log d+4)^2 .
$$

The lower logarithmic bound uses $d>\exp(\sqrt w-4)$.
Together with the earlier $\log d<0.83P$ this gives the range
required by both constructions.

## 3. The exact gap

Let $X=2^ap^b$, $M=d-3b$, $E=3a-c$. The two equations give
$3^T(X+1)^3=2^cp^d+1$. Thus for $\Lambda=MP-E\log 2-T\log 3$,

$$
 e^\Lambda=(1+1/X)^3-3^{-T}X^{-3}>1,\qquad
 0<\Lambda<3/X<\exp(-0.3dP).
$$

For the last inequality, the stage 78 degree estimate gives
$d<10000+(1+10^{-9})3\log X/P$, hence $\log X>0.31dP$.
Section 2 yields $0.99d\le M\le d$ and $T\le(\log d+4)^2P$.
Positivity of the gap supplies $E\log 2\le dP$.
[positive85](Gap85.lean) proves precisely this reduction.
[gcd85](Div85.lean) also gives $\gcd(M,E,T)\le3$ by the separation of
distinct integers after dividing out the common factor.

## 4. How the paper proof would finish

Use $L=\log d$ and $h=\lceil L\rceil$. Split according to the existence
of integers $\alpha,\beta,\gamma$ satisfying

$$
 \alpha E+\beta T=\gamma M,\qquad 0<\max(|\alpha|,|\beta|)\le1000L.
$$

* With such a relation, [TWO85.md](TWO85.md) reduces to rational bases
  and a polynomial in one variable. Its argument allows the slightly
  larger bound $1000h$. The projected exponent $S$ is $T$ if
  $\alpha\ne0$, and $E$ otherwise.
* Without a relation, [THREE85.md](THREE85.md) uses a grid over
  $\mathbb F_p^2$. Vanishing of a polynomial on the sum of two copies
  of the grid would force a line containing many grid points. The levels
  on this line then give a forbidden short relation.

Both constructions give an integer matrix $C$. Its real approximation
has very small error and rank at most $0.27N$, forcing $|\det C|<1$.
At the same time, after extracting powers of $p$, its diagonal
blocks are invertible modulo $p$, forcing $\det C\ne0$.
This is the contradiction.

### What Lean checks in the construction

| Component | Formal result |
|---|---|
| Separation in ordinary and translated grids | [Nodes85](Nodes85.lean) handles integral and modular coordinates. [Relation85](Relation85.lean) proves $\gcd(M,S)\le3H$ and $600H^2<M$ for $H=1000h$. |
| Diagonal minors | [Binom85](Binom85.lean) uses falling factorials and Vandermonde. [Grid85](Grid85.lean) proves the one-variable minor given the coordinate bounds, enumeration and units. It proves injectivity at the proposed two-variable depth given the coordinate bounds. |
| Real row spaces | [Span85](Span85.lean) gives rank bounds for both actual families of truncated binomial rows. It includes the column weights and affine shifts in the one-variable argument. |
| Real determinant | [Taylor85](Taylor85.lean), [Rank85](Rank85.lean) and [Matrix85](Matrix85.lean) prove that any matrix meeting the interpolation conditions is singular. |
| Arithmetic determinant | [Blocks85](Blocks85.lean) proves nonvanishing under the stated block conditions. A row of block $i$ receives a factor $p^{Hi(i+1)/2}$ before the column factors are removed. Reduction gives a block triangular matrix. |
| Final implication | [incompatible85](Close85.lean) rules out simultaneous data of the two kinds. [inverseOfConstruction85](Close85.lean) derives $a\le c$ conditional on the construction. |

For the translation into Lean, order the row blocks by $u=W-1-l$ and
the column blocks by increasing level. Both have the same size within
each construction. In the block lemma take $R=W-1$. In THREE take
block width $2V$ and level $v$. In TWO take width $jJ_0$ and level
$jv$. The matrix $A$ in the block lemma is obtained by removing the
entrywise factor $p^{(R-u)v_{\rm level}}$ from $C$.
The real prefactor in the interpolation lemma consists of the binomials
in THREE, and also the denominator and row constant of section 3 in TWO.

**Remaining Lean obligation.** Construct both records for the same
integer matrix from every instance of Narrow85. In particular this
requires the two-variable polynomial argument in section 3 of THREE,
the selection of the invertible minors, the rational-base construction
in TWO, the parameter and entry bounds and the indexing of the blocks.
The individual lemmas above do not by themselves discharge this obligation.
On the alternative route in [Close85.lean](Close85.lean),
inverseOfMatveev85 assumes the earlier Matveev statement, and
lowOfHeights85 assumes the archived height inputs to obtain $d<b,\ a<c$
on the stage 84 family. Neither premise is used by positive85.

## 5. Exact multiplicative relations

An independent consequence of the threshold removal is
[Arith85](Arith85.lean). Write $D=|ad-bc|$. In the inverse cubic
family we have $2D\mid q-1$ and

$$
 \operatorname{ord}_q(4)=D/\gcd(b,d),\qquad
 \operatorname{ord}_q(p^2)=D/\gcd(a,c).
$$

For $s=0,1,2$ the least common multiple of the orders modulo
$q^{s+1}$ equals $Dq^s$. For all $i,j\ge0$,

$$
 (2^i p^j)^2\equiv1\pmod{q^{s+1}}\quad\Longleftrightarrow\quad
 Dq^s\mid |di-cj|.
$$

In particular, under $\max(di,cj)<Dq^2$ the only such pairs modulo
$q^3$ are multiples of $(c,d)$. These statements require neither the
interpolation construction nor the external height assumptions.

## 6. Reproduction and trust

Use Lean 4.24.0, Mathlib v4.24.0, Python 3 and the Lean C toolchain
on Linux. Unpack [the stage 29 archive](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip).
Use the directory containing Finitud850.lean. Run the verifier in a
Mathlib environment with absolute search paths.

    lake env bash /path/to/repo/stage85/verify85.sh /path/to/Residuo15_850

The [verifier](verify85.sh) defaults to a rebuild from source. The
[recorded audit](verification.log) used `--reuse` with four workers,
rebuilding all 18 new modules plus 10 earlier dependencies and reusing
187 older compiled modules. The earlier-stage Lean sources were compared
with the GitHub base and the stage 29 archive. The only source
differences were trailing blank lines. Of 47 public theorem reports,
35 use only the standard axioms and 12 also depend on Lean.ofReduceBool
and Lean.trustCompiler through earlier computations. The audit checks
axiom dependencies. It leaves explicit theorem hypotheses in place.

For the numerical estimates, run in this directory

    python3 margins85.py | diff -u margins85.log -

The [diagnostic](margins85.py) uses rational arithmetic and bounds for
series. Its [output](margins85.log) records 73 strict inequalities and
10 identities. It is independent of the Lean proof and does not check
polynomial interpolation or matrix assembly.
