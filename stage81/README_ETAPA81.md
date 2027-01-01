# Stage 81 — the multiplier in the cubic branch

This continues [stage 80](../stage80/README_ETAPA80.md). The principal
result is [sharp81](Cubic81.lean), proved in Lean. On the cubic branch

$$
 \boxed{bk\le210},\qquad bk=210\ \Longrightarrow\ p\ge3^{1000},
 \qquad k=\frac{t-u}{\gcd(t-u,p-1)} .
$$

At $b=6$ and $u=3$ this leaves **24** multiplier values out of the
previous 48. A separate [paper argument](TRANSLATE81.md) with exact
rational checks reduces the broader list from 10213 to **652** triples.
The remaining values are necessary conditions only. No existence or
nonexistence conclusion for this branch or for unrestricted Erdős #850
follows from these counts.

## Scope

Assume Cubic850.Family850, with primes $p\ge5$, $q\ge11$, natural
exponents $a,c\ge3$, $6\mid b$, $b>0$, $d\ge5$, $r>0$, odd $u\ge3$,
$t>2u$, and

$$
 2^a p^b+1=3^r q,\qquad 2^c p^d+1=3^t q^u .
$$

The inverse branch considered here requires **$c<a$** and
**$p>970000000000000$**. There is no upper bound on $2^a$.
For the finite conclusions use the same
[scope80](../stage80/Range80.lean) as before. Either $p\le3^{5000}$
or the external [Matveev premise](../stage78/PrimeMatveev78.lean)
suffices. The audit of theorem dependencies does not discharge a
premise. Throughout, $P=\log p$, $w=t\log 3/P$, and logarithms are
natural.

## Changing the coordinates

The archived reduction gives $r=1$. Put $X=1+2^a p^b$, $T=t-u$,
$g=\gcd(T,p-1)$ and $k=T/g$. Then $g$ is even. By
[stage 79](../stage79/Main79.lean), $p^b$ divides $3^g-1$,
$\gcd(k,u)=1$ and $2bk<w$.
[SmallRoot81](SmallRoot81.lean) chooses $z=\pm3^{g/2}$ with
$z\equiv1\pmod {p^b}$. Write $2k=ju+s$ with $0<s<u$ and put
$x=Xz^j$. The signed coordinates satisfy

$$
 x^u z^s = 1+2^c p^d,\quad x,z\equiv1\pmod {p^b},\qquad
 |x|,|z|>p^b .
$$

Since $u$ is odd, $\gcd(s,u)=1$. The estimate $2^c<p$ from
[shift80](../stage80/Shift80.lean) gives $|x|^u\le p^d$. Thus
[fold81](Fold81.lean) and [bezout81](Bezout81.lean) yield

$$
 u\log|x|\le dP,\qquad 2k\log|z|\le wP,
 \qquad R\equiv1\pmod {p^b},\quad R^s\equiv x,\quad R^u z\equiv1\pmod {p^d}.
$$

For example, if $is=1+ju$ then $R=x^i z^j$ works. These steps hold
for every odd $u$ in the family without scope80.

## Two columns without a prime upper bound

On the cubic branch $s=1$ or $2$. When $w\ge450$,
[depth81](Depth81.lean) gives $2000b\le d$ without scope80.
Take $m=\lfloor(d+b-1)/(2b)\rfloor$, $K=3m+s$ and retain
$3j,3j+s$ for $0\le j\le m$. Let $A$ be the omitted indices in
$[0,K]$ and define

$$
 c_i=(-1)^{K-i}\binom Ki\prod_{h\in A}(i-h),\qquad
 B=\sum_{j=0}^m(c_{3j}+c_{3j+s}x)z^{m-j}.
$$

[Pair81](Pair81.lean) proves nonvanishing for either sign of each
coordinate. The omitted progression of length $m$ gives a divisor $D_0$
common to every coefficient with $m!\le2^mD_0$ by
[Factor81](Factor81.lean). [Divides81](Divides81.lean) applies the
normalized moment identity before evaluating at $R$ and proves
$D_0 p^d\mid B$. [Mass81](Mass81.lean) and [Lower81](Lower81.lean)
give $dP\le5m+\log|x|+m\log|z|$.

As $2mb<d+b$ and $m\ge1000$, [slope81](Slope81.lean) proves

$$
 2.665bkP<wP+10k,\qquad 2.616bk<w,
 \qquad 1000w\le t\ \Longrightarrow\ 2.663bk<w .
$$

These inequalities need no Matveev input. With scope80 the two-column
calculation gives $bk\le318$ by [cubic81](Main81.lean).

## Using the third column

For $u=3$ and scope80, [Caps81](Caps81.lean) improves the global
ceiling to $w<856$. [Short81](Short81.lean) gives $w<400$ when
$d\le17000000$. The four finite plans in [Plans81](Plans81.lean)
are checked in Lean. Suppose $bk\ge210$. Then $w>420$, so
$d>17000000$. The upper bound from stage 80 is $d\le1200000000000$.
In particular $10000b\le d$.

Use $D=d/b$ and set $m=\lfloor\alpha D\rfloor$,
$n=\lfloor0.334D\rfloor$, $l=\lfloor\gamma D\rfloor$. Use columns
$i=0,1,2$ containing $x^i z^j$ for $0\le j\le m,n,l$ respectively.
The integer index of the monomial is $3(m-j)+si$.
[Support81](Support81.lean) proves the congruence with the corresponding
power of $R$ after multiplication by $R^{3m}$. There are $m+n+l$
nodes for which increasing the index by 3 divides the value by $z$.

The interpolation polynomial of the data has degree at least $m+n+l$.
Indeed $zF(Y+3)-F(Y)$ vanishes at those nodes and has the same degree
as $F$ because $z\ne1$. [Translate81](Translate81.lean) and
[Retain81](Retain81.lean) select a subset of size $N+1$ with
$N\ge m+n+l$ and a nonzero integer interpolation sum. With
$K=3m+4$, [Estimate81](Estimate81.lean) and [Triple81](Triple81.lean)
give the necessary inequality

$$
 dP\le K\log 2+(K-N)\log K+HdP
$$

whenever all monomials have absolute value at most $\exp(HdP)$.
[Grid81](Grid81.lean) proves $N\ge D$ and $K\le1.591D$, including
the rounding errors. Since $\log K\le29$, the first two terms together
are below $18.3D$.

Each row below gives a contradiction under its indicated lower bound
on $bk$. The column $W$ bounds $\log|z|/(bP)$ above. The three
monomial costs are at most $\alpha W$, $1/3+0.334W$ and
$2/3+\gamma W$, all bounded by $H$. In each row $(1-H)bP>18.3$.

| Range | Ceiling on w | Assumed bk | W | α | γ | H |
|---|---:|---:|---:|---:|---:|---:|
| $t<100w$ | 716 | ≥ 210 | 1.706 | 0.5300 | 0.1400 | 0.9070 |
| $100w\le t<1000w$ | 789 | ≥ 210 | 1.880 | 0.5100 | 0.1600 | 0.9680 |
| $1000w\le t$ | 856 | ≥ 216 | 1.982 | 0.5026 | 0.1650 | 0.9965 |

Since $6\mid bk$, [sharp81](Cubic81.lean) follows. Equality requires
$t\ge1000w$, equivalently $p\ge3^{1000}$. For $b=6$ the list is
$1\le k\le35$ with $3\nmid k$. It has 24 entries, or 23 if
$p<3^{1000}$. The count of 24 is independent of the next section.

## General odd exponents

[TRANSLATE81.md](TRANSLATE81.md) applies the same translation lemma
to more columns. [screen81.py](screen81.py) checks rational inequalities
and outputs [306 pairs](pairs81.csv) and [652 triples](triples81.csv).
The earlier paper list is used only for a final inclusion check.
[Candidates81](Candidates81.lean) verifies the new list lengths and
bounds. Its theorem screened81 takes the noncubic screening statement
as an explicit hypothesis. The general construction and its scalar
tests are not yet fully formalized.

## Reproduction

Use Lean 4.24.0, Mathlib v4.24.0 and Python 3. Unpack
`research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip`
from this repository. Supply the directory containing Finitud850.lean.

    lake env bash /path/to/repo/stage81/verify81.sh /path/to/Residuo15_850

The default rebuilds the project dependencies from source. The recorded
[run](verification.log) used `--reuse` for precompiled earlier stages.
All current modules are compiled in a fresh directory. The script
compares the generated plans and both CSVs byte for byte and checks
the public theorem reports against propext, Classical.choice and Quot.sound.
