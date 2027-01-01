# Stage 88 — A simultaneous projective sieve for odd multiples of three

Let $p\ge5$ and $q\ge11$ be primes, $a,c\ge3$, $b,d,r,t\ge1$ and
$u\ge3$ natural numbers, with $6\mid b$, $u$ odd and $3\mid u$. Suppose

$$
 2^a p^b+1=3^r q,\qquad 2^c p^d+1=3^t q^u .
$$

**Every solution must satisfy $u\ge9$ and $b<d$.** This is
[Stage88.orientation88](Close88.lean). It eliminates all 181 candidate
pairs in the $d<b,\ u>3$ branch of [stage 87](../stage87/README_ETAPA87.md).
There is no ordering assumption on $a,c$ or $t,u$ and no upper bound on
the primes.

**If $b\ge630$ then $29b^2<230d$**, by
[Stage88.quadratic88](Quadratic88.lean). This second result uses only
standard Lean axioms. The sharper bounds in the two ranges are given
below. The general Erdős problem remains open in this work. In
particular, the sieve gives no exclusion for all $b<d$ or for $3\nmid u$.

## 1. Reducing the exponent pairs

[Stage87.noCubic87](../stage87/Close87.lean) treats $u=3$ in both
orientations. The archived algebraic reduction gives $r=1$, odd $d$,
$\gcd(t,u)=1$, $p^b<q$, $a\ge5$ and $\gcd(a,6)=1$. Thus $d=b$ is
impossible. For $d<b$ and $u>3$, stage 87 gives $bu<1890$.
Its [list](../stage87/Pairs87.lean) contains precisely the 181 pairs

$$
 (b,u)=(6m,3n),\qquad 3\le n\le103,\quad n\text{ odd},\quad
 1\le m\le\lfloor104/n\rfloor .
$$

Write $g=\gcd(m,d)$, $B=m/g$, $D=d/g$. Then $D$ is odd, $D<6B$,
$\gcd(B,D)=1$ and $(6B,u)$ is still on the list. This is
[primitive88](Primitive88.lean). For the rest of the sieve $D$ denotes
the reduced exponent. In particular $3\mid D$ implies $3\mid d$, so
the archived reduction forces $t=1$ and $u\ge77$ in that case.

## 2. Passing to shared residues

Set $M=2661120$, $a=6j+A$ with $A\in\{1,5\}$, and choose

$$
 R+jD\equiv cB\pmod{M/6},\qquad T+u\equiv t\pmod M .
$$

This choice works for either sign of $t-u$. Take a prime
$\ell\ge5$ with $\ell-1\mid M$ and $\ell\ne p,q$. In its field put

$$
 y=2^j p^m,\quad X=1+2^A y^6=3q,\quad z=3^T X^u-1=2^c p^d .
$$

All three elements are nonzero. Since $mD=dB$ we get the necessary relation

$$
 z^{6B}=2^{6R}y^{6D}.
$$

[Project88](Project88.lean) proves this relation and its reduction to
each smaller period. The same $R,T$ work at every prime, while the
test permits a different local $y$ at each prime. This relaxation
preserves every possible solution.

Two additional checks are essential.

* **Vanishing bases.** [Exceptions88](Exceptions88.lean) screens the
  107 candidate primes $5\le\ell\le500000$ with $\ell-1\mid5322240$,
  a superset of the characteristics needed. Fixing $p$ at each candidate,
  the test lifts the six original exponent residues through periods
  $12,36,72,360$ and checks
  $3^t(1+2^a p^b)^u=3^u(1+2^c p^d)$ in auxiliary fields. Positive
  exponents on potentially zero bases use positive representatives.
  No row remains. This excludes $p=5$ in particular, so $p\ge7$.
  Then $3q=1+2^a p^b\ge1+32\cdot7^6$ gives $q>500000$.
* **Powers of two.** [Dyadic88](Dyadic88.lean) proves $8\mid T$ and
  the restrictions below. Also $3\nmid T$, since $3\mid u$ and
  $\gcd(t,u)=1$.

| $A$ | Allowed residues of $T$ |
|---|---|
| $1$ | $0$ or $96u$ modulo $256$ |
| $5$ | $0$ or $24u$ modulo $64$ |

Indeed $c\ge10$ and $p^b\equiv1\bmod 8$. For $A=1$ either $a=7$
or $a\ge13$. In the first case $X\equiv129\bmod1024$ and
$3^{96}\cdot129\equiv1\bmod1024$. In the second $X\equiv1\bmod1024$.
For $A=5$ use $a=5$ or $a\ge11$ and $3^{24}\cdot33\equiv1\bmod256$.
The orders of $3$ in the two groups are $256$ and $64$ respectively.
This helps remove spurious local witnesses. For example $A=1,y=1,R=B$
and $T\equiv1-u$ give $X=3,z=2$ in every odd field of characteristic
at least five, even though the dyadic constraints may fail.

## 3. From local witnesses to the height contradiction

[FieldData88](FieldData88.lean) lists 89 primes at eleven levels.
[DataProof88](DataProof88.lean) checks primality and the divisibility
conditions in the kernel. At a level $N$, each field uses a table of
sixth powers. [Engine88](Engine88.lean) keeps a table only if the
index lookup covers every nonzero sixth power. [Pass88](Pass88.lean)
proves that a witness passes the resulting test. The verification is
one-sided, so omitting a field would only weaken the sieve.

[Sieve88](Sieve88.lean) starts at period 6. At each step $N\to fN$
it lifts $R$ modulo $N/6$ and $T$ modulo $N$, testing the new fields
and the reductions of the shift conditions.
[Reach88](Reach88.lean) proves by lifting digits that every genuine
solution reaches the last level. [Check88](Check88.lean) combines
eight blocks, split by $A$ and the index of $u$ modulo four. Its
consequence for every surviving row is

$$
 u\ge23,\qquad (T+u)\bmod 2661120\ge21000,\qquad t\ge21000.
$$

The [independent C++ enumeration](crosscheck88.cpp) lists sixth
powers by direct multiplication and generates the primes by trial
division. Selected rows of its [output](crosscheck88.csv) are below.
The pairs are **reduced** $(6B,u)$ and a row includes $D,A,R,T$.

| Period | Pairs | Triples including $D$ | Rows |
|---:|---:|---:|---:|
| 24 | 181 | 2292 | 29172 |
| 15120 | 162 | 1925 | 40200 |
| 166320 | 71 | 502 | 1206 |
| 665280 | 19 | 107 | 370 |
| 2661120 | 10 | 43 | 104 |
| After the height test | 0 | 0 | 0 |

In this independent run the final 104 modular rows have
$t\equiv1330561\bmod2661120$. Of these, 98 have $u=33$ and six
have $u=129$. These exact statistics are diagnostic. Lean only uses
the two threshold comparisons above and does not read the CSV.

For a genuine solution, $p^b<q$ and the second equation imply

$$
 3^t p^{bu-d}\le2^c .
$$

Indeed $3^t p^{bu}<2^c p^d+1$ and both sides are integers.
Since $23d\le bu$ and $t\ge21000$ we have $(p^d)^{22}\le2^c$ and
$c\ge21000$. Write $Q=q^{u/3}$. Now $2^c p^d+1=3^t Q^3$ with
$\gcd(t,3)=1$, contrary to [Stage87.cubic87](../stage87/Cubic87.lean).
[Late88](Late88.lean) even allows $t\ge14000$ in this argument.
[Close88](Close88.lean) joins the proof to the original equations.

## 4. Bounds in the remaining orientation

For $b\le d$ the half-exponent inequality from the archived reduction
reads $p^b<3^{\lfloor|t-u|/2\rfloor}$. This gives two complementary
bounds without any comparison between $a$ and $c$.

**When $t\le2u$**, we have $|t-u|\le u$. Using $3^{29}\le5^{20}$
gives $29b<10u$. For $b\ge60$ we get $bu\ge9500$. Whenever $bu\ge9500$
and $23d\le bu$, the inequality $p^{bu-d}\le2^c$ gives
$c\ge21000$ by $bu-d\ge25\cdot363$ and $2^{58}\le5^{25}$.
The same cubic contradiction gives $bu<23d$.
Thus [short88](Short88.lean) proves $29b^2<230d$ in this range.

**When $t>2u$**, put $P=\log p$, $C=c\log 2$ and $w=t\log3/P$.
Here $w\ge2b$. The ternary determinant estimates from stages 80,
85 and 87 give $t\ge2394$ and $L\,t\log3<C+dP$ with these choices.

| Lower bound on $b$ | $L$ | Consequence |
|---:|---:|---:|
| $133$ | $420$ | $840b<23d$ |
| $630$ | $40000001$ | $80000002b<23d$ |
| $3125$ | $32(2b)^3$ | $512b^4<23d$ |

For $w<6250$, [floor87](../stage87/Lower87.lean) gives $p\ge40000$
and hence $9w\le t$. Apply [plan87](../stage87/Plan87.lean) or
[smallPlan85](../stage85/SmallPlan85.lean) as appropriate. For
$w\ge6250$, [reuse85](../stage85/SmallGrowth85.lean) gives the
factor $32w^3$. If $23d\le2Lb$, then $23dP\le L\,t\log3$.
Consequently $22dP<C$ and $C>(22/23)L\,t\log3>21000\log2$.
This contradicts cubic interpolation again. [Reverse88](Reverse88.lean)
proves all three bounds for the archived family with $b\le d$.
Here $d\ge5$ follows from the indicated thresholds on $b$.

For $b\ge630$, stage 87 alone gives $b\le d$, since $bu\ge1890$.
The last two rows imply $29b^2<230d$ on $630\le b<3125$ and
$b\ge3125$ respectively. Combining with the first range gives the
uniform quadratic inequality without using the finite sieve.

## 5. Reproduction

Use Lean 4.24.0, Mathlib v4.24.0, the Lean C toolchain on Linux and
Python 3.9 or later. Unpack the
[stage 29 archive](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip).
Use the directory containing Finitud850.lean. Run from a Mathlib
environment with absolute search paths.

    lake env bash /path/to/repo/stage88/verify88.sh /path/to/Residuo15_850

The [verifier](verify88.sh) rebuilds local modules in a fresh directory
by default. The [recorded run](verification.log) used `--reuse`
and five workers. It rebuilt all 26 new modules and 25 dependencies,
including all 14 stage 87 modules, and reused 261 earlier objects.
The compiled plugins use C generated by Lean from the listed sources.

Of 43 public theorem reports, 29 have only standard axioms or none.
The remaining 14 also use `Lean.ofReduceBool` and `Lean.trustCompiler`.
These include the eight projective blocks, the fixed-base check and
the full exclusion. In [ofChecks88](Close88.lean), the two finite tests
are explicit hypotheses and the implication uses only standard axioms.
The combined [noLower88](Close88.lean) also inherits the earlier
native computation from the cubic exclusion. No proof uses a placeholder.

For the optional independent checks run the following in this directory.

    python3 check_exception88.py
    g++ -std=c++17 -O3 crosscheck88.cpp -o crosscheck88
    ./crosscheck88 > reproduced.csv
    diff -u crosscheck88.csv reproduced.csv

The [Python check](check_exception88.py) reports 72, 60, 18 and 0
remaining fixed bases at successive levels. The [C++ check](crosscheck88.cpp)
also tests the stated final residue and the counts for $u=33,129$.

