# Stage 83 — Exclusion of the entire cubic branch with b = 6 and u = 3

[Stage 82](../stage82/README_ETAPA82.md) isolated the multiplier $k=1$ under
additional hypotheses. This stage proves a stronger result. The key
arithmetic obstruction applies to every tuple of `Cubic850.Family850`.
In the cubic branch a new finite calculation in Lean forces precisely
the residue that the obstruction forbids.

## Statement

[noPositive83](Positive.lean) proves that the following two equations cannot
hold together for primes $p\ge5$ and $q\ge11$, with integers
$a,c\ge3$ and $d,r,t\ge1$.

$$
  2^a p^6+1=3^r q,\qquad 2^c p^d+1=3^t q^3 .
$$

[noCubic83 and noPair83](Close83.lean) cover the original family with
$d\ge5$ and $t>6$. The extended result includes the smaller exponents.
The proof covers both orderings of $a,c$ and of $b,d$. The result requires
no extra lower bound on $p$, no estimate for linear forms in logarithms,
no list of multipliers, and neither of the external screens of stage 82.
This result concerns the simultaneous equations. Other families and
exponents in Erdős #850 remain open in this investigation.

| Lean result | Content | Verification |
|---|---|---|
| [cubeOrderExclusion83](Cube83.lean) | Direct contradiction in the exact-order subcase | Standard axioms |
| [exact83 and exactLift83](Exact83.lean) | Exact valuation, orders modulo prime powers and the cyclotomic factor | Standard axioms |
| [noSixFull83](Full83.lean) | Every tuple in the whole family satisfies $t-u\not\equiv6\pmod8$ | Standard axioms |
| [viaEmpty83 and noCubicOfCheck83](Main83.lean) | Reduction to emptiness of two explicit lists | Standard axioms |
| [one83](NativeOne83.lean) and [five83](NativeFive83.lean) | Evaluation of those lists for $a\equiv1,5\pmod6$ | Lean native_decide |
| [checked83, noCubic83 and noPair83](Close83.lean) | Finite residue theorem and final exclusion | Inherit the two native evaluations |
| [noPositiveOfCheck83 and noPositive83](Positive.lean) | All positive $d,t$ | Standard axioms for the implication, native evaluations for the conclusion |

## 1. The last multiplier and the exact power of p

Put $T=t-3$. In the residual case from stage 82 one has $r=1$, $c=3$,
$t\equiv1\pmod3$, $T\equiv6\pmod8$, $p\equiv3\pmod4$,
$a\ge5$ odd, $d>6$ odd and $T=\operatorname{ord}_p(3)$.
These are the relevant properties of that case. The definition
$k=T/\gcd(T,p-1)$ by itself would only give $T\mid p-1$ when $k=1$.

Write $X=3^{(t-1)/3}q$ and $Y=3q=1+2^ap^6$. Then

$$
  8p^d+1=3X^3=3^T Y^3 .
$$

Reduction modulo $p^6$ gives $p^6\mid 3^T-1$. If $p^7$ divided the
same difference, reduction modulo $p^7$ would give
$1\equiv Y^3\equiv1+3\cdot2^a p^6$, impossible for $p\ge5$.
Thus $v_p(3^T-1)=6$. At the exact order, lifting the exponent and
factoring the cyclotomic product in [OrderLift83](OrderLift83.lean) give

$$
 \operatorname{ord}_{p^n}(3)=T p^{\max(n-6,0)}\quad(n\ge1),
 \qquad v_p(\Phi_T(3))=6 .
$$

For the contradiction it suffices to retain the divisibility by $p^6$.
The exact order rules out $p\mid3^{T/2}-1$, so $p^6\mid3^{T/2}+1$.
This is [orderPlus83](Cube83.lean). The next argument uses this sign
without needing minimality of the period.

## 2. A reciprocity obstruction for the whole family

Now set $T=t-u$ with arbitrary $6\mid b$, $b>0$, odd $u\ge3$ and
$t>2u$. All remaining bounds and equations are those of
`Cubic850.Family850`. Suppose $T\equiv6\pmod8$.

* The reductions in Finitud850 give $r=1$, odd $a\ge5$, odd $d$ and
  $2^{\min(a,c)-2}\mid T$. Hence $c=3<a$. The estimate
  [extremosFuertes21](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip)
  then gives $d>(u+2)b>b$.
* Set $Y=1+2^ap^b=3q$. The identity $3^TY^u=8p^d+1$ gives $p\equiv1\pmod3$.
  Modulo 32 its left side is $3^6\equiv25$, so $p\equiv3\pmod4$.
  Also $p^b\mid3^T-1$. By quadratic reciprocity 3 is a nonsquare
  modulo $p$ and $T/2$ is odd. Hence $p\nmid3^{T/2}-1$ and
  $p^b\mid3^{T/2}+1$. See [Sign83](Sign83.lean).
* Define $K=3^{T/2}Y^{(u-1)/2}$. Then $YK^2=8p^d+1$,
  $K\equiv11\pmod{16}$ and $p^b\mid K+1$. See [Square83](Square83.lean).

Take the two positive integers

$$
 A=\frac{K+1}{4p^b},\qquad D=\frac{K-1}{2}.
$$

Since $p^b\equiv1\pmod4$, we have $A\equiv3\pmod4$.
Subtract $Y$ from $YK^2$ and divide by $8p^b$. This gives the identity

$$
 YAD+2^{a-3}=p^{d-b}.
$$

Modulo $p$ we have $D\equiv-1$ and $Y\equiv1$. The identity thus
gives both congruences in [Factor83](Factor83.lean).

$$
 p^{d-b}\equiv 2^{a-3}\pmod A,\qquad A\equiv2^{a-3}\pmod p.
$$

The exponent $d-b$ is positive and odd, while $a-3$ is even.
Since the moduli are odd, both Jacobi symbols $(p/A)$ and $(A/p)$
are $+1$. Their product must be $-1$ because both moduli are 3 modulo 4.
The use of the Jacobi symbol permits composite $A$.
[Reciprocity83](Reciprocity83.lean), [Exclude83](Exclude83.lean) and
[Full83](Full83.lean) complete the proof.

## 3. Why the excluded residue is forced for the cubic branch

Return to $b=6$, $u=3$. The algebraic reduction proves $r=1$,
$a\equiv1,5\pmod6$, $\gcd(d,6)=1$, $2\mid T$ and $3\nmid T$.
In this section $A$ denotes the residue of $a$ and $D$ the residue of $d$.
Write $a=6j+A$. For a multiple $M$ of 36 define

$$
 D=d\bmod(M/6),\quad R=(c-jd)\bmod(M/6),\quad U=T\bmod M.
$$

For every prime $5\le\ell\le500000$ with $\ell-1\mid M$, the element
$y=2^jp$ in the prime field satisfies

$$
 \left(3^U(1+2^Ay^6)^3-1\right)^6=2^{6R}y^{6D}.
$$

Indeed $1+2^Ay^6=3q$, and before reducing the exponents the left side
is $(2^cp^d)^6$. The power of 2 on the right can use the nonnegative
representative $c+(M-1)jd$. If $\ell=p$, then $y=0$ and $D$ is
positive because it is odd. If $\ell=q$, the vanishing cube is allowed.
[Normalize83](Normalize83.lean) treats both possibilities. The bound
500000 limits the auxiliary primes only.

[Sieve83](Sieve83.lean) enumerates residues at increasing moduli. From
$m$ to $mf$ the lifts add independent digits $i,j',k'$ in $[0,f)$
times $m/6,m/6,m$ respectively to $D,R,U$. When $8\mid M$ we discard
$U\equiv6\pmod8$ because section 2 has already excluded it.
[Reach83](Reach83.lean) proves that a counterexample at the final level
would survive every intermediate level, and [Main83](Main83.lean) connects
this to the actual lists.

[FieldData83](FieldData83.lean) contains 75 auxiliary primes paired with
candidate generators. [DataProof83](DataProof83.lean) checks primality,
size and period divisibility by kernel reduction. [Index83](Index83.lean)
checks coverage of every sixth power of a nonzero element for each table
used. No assertion about a generator is trusted. A failed coverage check
would skip the field. [Tables83](Tables83.lean) and [Pass83](Pass83.lean)
justify the power tables and the scan in [Engine83](Engine83.lean).
The test allows a different witness in each field, so passing a level
does not assert that a simultaneous integer solution exists.

| Modulus $M$ | Remaining for $A=1$ | Remaining for $A=5$ |
|---:|---:|---:|
| 36 | 32 | 59 |
| 180 | 926 | 1678 |
| 360 | 2308 | 3042 |
| 2520 | 16204 | 22736 |
| 5040 | 14662 | 23946 |
| 15120 | 7914 | 11434 |
| 166320 | 382 | 528 |
| 332640 | 2 | 6 |
| 665280 | **0** | **0** |

Each row counts triples at the new modulus after lifting and filtering.
At the final step the fields are 193, 449, 577 and 2113.
The two empty lists force $T\equiv6\pmod8$, giving the contradiction.
In particular the persistent local witnesses from stage 82 have
$U=M-2$ at the final level. The reciprocity argument rules out this
residue for global solutions.

## 4. Removing the remaining restrictions on d and t

The corollary [Positive.lean](Positive.lean) starts directly from the
two equations, with $d,t>0$. The algebraic reduction gives
$t+76\le3$ or $3+76\le t$, so $t\ge79$. If $d\ge5$, the family
result applies. If $d<5$, the implication $d<b\implies a<c$ in
`positive_core` forces $8\mid t-3$ because $a\ge5$. The normalization
uses only odd $d$ and $3\le t$ once $r=1$ is known. Thus the same
two lists again force $t-3\equiv6\pmod8$, which is impossible.
No additional finite evaluation is required.

## 5. Separate results for future use

* [Frobenius83](Frobenius83.lean) considers odd $h\equiv2\pmod3$
  dividing $p-1$ with $3^{2h}(1+2^ap^6)^3=8p^d+1$.
  Reducing at a prime divisor of $h$ rules out prime powers for $h$.
  [Gap83](Gap83.lean) shows that for $h>1$ with these restrictions,
  exact order $2h$ and $p^6\mid3^h+1$, one can remove a proper divisor
  $v$ with $v^2\ge h$ and still have $p^6<3^{h-v}$.
* [unique83](Unique83.lean) proves that a fixed $p>970000000000000$
  determines at most one tuple in the whole $c<a$ family. The exponents
  $a,b,u$ may vary. For two tuples, elimination modulo $3^m$ with
  $m=\min(t,t')$ gives $cd'\equiv c'd\pmod{3^{m-1}}$ by lifting
  powers of 4. Bounds from stage 79 put both products below that modulus.
  Coprimality identifies the pairs $(c,d)$ and $(c',d')$, and the other
  coordinates follow. The proof of the cubic exclusion is independent
  of this result and of its additional size hypothesis.

## 6. Reproduction and trust

Use Lean 4.24.0, Mathlib v4.24.0, Python 3 and the Lean C toolchain
on Linux. Unpack [the stage 29 archive](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip).
Use the directory containing Finitud850.lean as the argument.

    lake env bash /path/to/repo/stage83/verify83.sh /path/to/Residuo15_850

[verify83.sh](verify83.sh) builds in an empty directory. It compiles four
pure Lean modules to a shared library using Lean's generated C code, then
loads that library to evaluate the two lists. The [recorded run](verification.log)
uses `--reuse` for 86 earlier dependencies needed only by Unique83. All
25 new modules are rebuilt, as are all three project dependencies of
the main proof, Finitud850, Extremos21 and RecoverShift63. Omitting
`--reuse` rebuilds the earlier uniqueness dependencies too.

The main audit checks 61 public theorems separately. In that audit the
two evaluations and their three listed consequences use `Lean.ofReduceBool` and
`Lean.trustCompiler` in addition to the standard axioms. The finite
calculations therefore rely on Lean's compiler. The pure implication
in Main83 can also be used with a different verification of the lists.
At the end [positive83.py](positive83.py) separately checks the two
additional theorems of [Positive.lean](Positive.lean) against the built
modules. See [Positive.log](Positive.log) for the corresponding audit.
Only the final corollary inherits the native evaluations.

For a separate diagnostic with a C++17 compiler, run

    lake env bash /path/to/repo/stage83/crosscheck83.sh

[Trace.lean](Trace.lean) records all 18 counts. [direct83.cpp](direct83.cpp)
rediscovers the auxiliary primes by trial division and evaluates the
actual image of the sixth-power map, including zero, without generator
tables. [crosscheck83.sh](crosscheck83.sh) compares the two traces
against [direct83.csv](direct83.csv). See [crosscheck83.log](crosscheck83.log).
This diagnostic supplies no premise to Lean.
