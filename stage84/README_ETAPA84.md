# Stage 84 — An arithmetic restriction for every cubic exponent pair

[Stage 83](../stage83/README_ETAPA83.md) excluded $b=6$ for $u=3$.
Here $b=6m$ with **arbitrary positive $m$**. For primes $p\ge5$,
$q\ge11$ and natural exponents $a,c\ge3$, $m,d,r,t\ge1$, suppose that

$$
2^a p^{6m}+1=3^r q,\qquad 2^c p^d+1=3^t q^3 .
$$

Write $g=\gcd(m,d)$ and $L=221760=2^6\cdot 3^2\cdot5\cdot7\cdot11$.
[Stage84.cubic84](Close84.lean) proves

$$
\boxed{\gcd(m/g,L)\ge105.}
$$

There is no extra bound on $p$, no ordering of $a,c$ or $b,d$, and
no analytic hypothesis in this theorem. It covers $d=1$ as well.
The proof uses native computations in Lean. In particular

* $m\ge105g$, so $b\ge630g$. This excludes all 104 positive multiples
  of six up to 624.
* Even discarding $d$, we have $\gcd(m,L)\ge105$ by [lower84](Close84.lean).
  This excludes **205392 of the 221760** classes of $m$ in a full
  period, exactly $389/420$. This is a fraction of residue classes.
  It does not measure how much of Erdős #850 is solved.
* [listIff84](Divisors84.lean) gives an equivalent form. At least one of
  the following 18 integers must divide the reduced exponent $m/g$.

$$
105,110,112,120,126,132,140,144,154,160,165,168,176,180,192,198,231,385 .
$$

For example, at $b=630$ this requires $\gcd(105,d)=1$. All multiples
of the listed numbers are still subject to the original equations.
The sieve does not prove that any such tuple exists. The remaining
cubic cases and the general problem are open in this investigation.

## 1. Dividing the exponent pair before reducing it

The archived algebraic reduction gives $r=1$, $a\ge5$, $a,d$ coprime
to 6, $t\ge79$ odd and $3\nmid t$. Set

$$
a=6j+A,\quad A\in\{1,5\},\quad T=t-3,\quad
y=2^jp^m,\quad Y=1+2^Ay^6=3q,\quad z=3^TY^3-1=2^c p^d.
$$

Put $m'=m/g$, $d'=d/g$ and $D=\gcd(d',385)$. The eight possible
values of $D$ are $1,5,7,11,35,55,77,385$. Take $M=6L=1330560$.
[Project84](Project84.lean) works over the larger common modulus
$4M$. It uses the Chinese remainder theorem to choose $e>0$ with

$$
 d'e\equiv D\pmod{4M},\qquad m'e\equiv1\pmod D .
$$

Indeed $D=\gcd(d',4M)$ and $D$ is coprime to $4M/D$.
Use the inverse of $d'/D$ modulo $4M/D$ and the inverse of $m'$
modulo $D$. This never inverts a nonunit.
[Primitive84](Primitive84.lean) proves that $e$ is a unit modulo $L$.
Writing $B_0=m'e$ and $D_0=d'e$ gives the **exact identity**
$mD_0=dB_0$. Reduce $B=B_0\bmod L$, $R=cB_0-jD\bmod L$ and
$U=T\bmod M$. At every auxiliary prime $\ell$ with $\ell-1\mid M$
where $p,q$ are units, we obtain

$$
  yYz\ne0,\qquad
  \left(3^U(1+2^A y^6)^3-1\right)^{6B}
     =2^{6R} y^{6D} \quad\text{in }\mathbb F_\ell .
$$

This follows by comparing $z^{6B_0}$ with $y^{6D_0}$ before the
exponents are reduced. In particular a zero **exponent** $B$ poses
no problem. [Transfer84](Transfer84.lean) proves that
$\gcd(m',L)\le100$ forces $\gcd(B,L)\le100$ and $B\equiv1\bmod D$.
The next divisor of $L$ above 100 is 105.

## 2. Exceptional characteristics

The [91 field characteristics](FieldData84.lean) need separate
treatment when $p$ or $q$ is one of them.
[Exception84](Exception84.lean) checks that the table contains every
prime in $[5,500000]$ whose predecessor divides $M$.
[Aux84](Aux84.lean) uses $q>2^{17}$ and runs a second sieve with
each listed $p$ held fixed. This time one keeps $(a,m,c,d,T)$ and
tests the unscaled equations with $Y=3q$. The exponents of $p$ are
represented by positive lifts, so they still give zero when $\ell=p$.

| Modulus | 12 | 24 | 72 | 360 |
|---|---:|---:|---:|---:|
| Rows over all 91 bases | 464 | 11648 | 28 | 0 |

The intermediate counts are in [auxTrace.csv](auxTrace.csv).
[auxEval84](AuxEval84.lean) evaluates the final emptiness assertion.
This also excludes $p=5$, whence $q\ge(2^5 7^6+1)/3>500000$.
Thus both original primes are units in all the fields used above.

## 3. The second reciprocity restriction

[Stage 83](../stage83/Full83.lean) already excluded $T\equiv6\bmod8$
on the archived family. The new [fourShift84](FourShift84.lean)
proves that $T\equiv4\bmod8$ forces $c=4$, $p\equiv5\bmod8$ and

$$
(a=5,\ T\equiv12\bmod32)\quad\text{or}\quad
(a\ge7,\ T\equiv4\bmod32).
$$

For $d<5$ the archived small-exponent reduction directly gives
$8\mid T$ in the cubic system. [Main84](Main84.lean) handles this
before invoking the family results.

To see the new obstruction, $2^{\min(a,c)-2}\mid T$ gives $c\le4$,
and reduction modulo 16 rules out $c=3$. At $c=4$, $d>b$.
With $K=3^{T/2}Y$ one has $YK^2=16p^d+1$ and $K\equiv9\bmod16$.
If $p\equiv3\bmod4$, then $p^b\mid K-1$ since $K$ is a square
modulo $p$ and $K^2\equiv1\bmod p^b$. Write

$$
 H=\frac{K-1}{8p^b},\qquad J=\frac{K+1}{2}\equiv5\bmod8,\qquad
 YHJ+2^{a-4}=p^{d-b}.
$$

Now $H\equiv-2^{a-4}\bmod p$ and $5H+2^{a-4}\equiv p\bmod8$.
Both $a-4$ and $d-b$ are odd. This gives
$\left(\frac{p}{H}\right)=\left(\frac2H\right)$ and
$\left(\frac{H}{p}\right)=\left(\frac{-2}{p}\right)$.
[FourJacobi84](FourJacobi84.lean) checks the contradiction by
quadratic reciprocity in all residues modulo 8, including composite $H$.
Therefore $p\equiv1\bmod4$. Also $p\equiv2\bmod3$ by the second
equation. Euler's criterion applied to $3^T\equiv1\bmod p$ now forces
$p\equiv5\bmod8$. Finally [Four84](Four84.lean) compares
$3^TY^3$ with $81$ modulo 128, distinguishing $Y\equiv33$ from
$Y\equiv1$.

## 4. Checking the projective search

For each of 16 pairs $(A,D)$, [Sieve84](Sieve84.lean) lifts
$(B,R,U)$ through the following periods $N$. The first two coordinates
are taken modulo $N/6$ and the third modulo $N$.
At every step it requires $B\equiv1\bmod\gcd(D,N/6)$,
$\gcd(B,N/6)\le100$, even $U$, $3\nmid U$ and, once $8\mid N$,
$U\not\equiv6\bmod8$. Each new prime tests the field equation above.

| Period $N$ | Rows summed over the 16 pairs |
|---:|---:|
| 36 | 2416 |
| 180 | 39724 |
| 360 | 120912 |
| 2520 | 522924 |
| 5040 | 541204 |
| 15120 | 324236 |
| 166320 | 5238 |
| 332640 | 130 |
| 665280 | 22 |
| 1330560 | 2 |
| After the shift restriction modulo 32 | 0 |

The two rows in the [independent calculation](crosscheck84.cpp) are

$$
(A,D,B,R,U)=(1,1,198632,18867,386348),\quad
(1,1,198632,129747,386348).
$$

Both have $U\equiv12\bmod32$, forcing $a=5$ by the reciprocity
argument. This contradicts $A=1$. The numerical table is a diagnostic.
Lean establishes final emptiness directly for each pair.

[Engine84](Engine84.lean) checks that the table contains every nonzero
sixth power. If the check or the nonzero-generator test fails, the
program drops the field, which can only weaken the sieve.
[Pass84](Pass84.lean) proves that a true field witness passes the
optimized test. [Reach84](Reach84.lean) proves that the projection of
a putative solution survives every lift, including the last restriction.
[Checked84](Checked84.lean) collects the 16 native evaluations.

## 5. Consequences in the inverse orientation

[Range84](Range84.lean) concerns the archived family with $u=3$,
$d\ge5$ and $t>6$. For **$c<a$ and $p>970000000000000$**,
[inverse84](Range84.lean) proves the following without the Matveev input.

$$
 p>3^{30000000},\qquad d>11300000000000000,\qquad
 v_p(3^{p-1}-1)=b\ge630 .
$$

Write $P=\log p$, $w=t\log(3)/P$ and $k=T/\gcd(T,p-1)$.
[Stage 81](../stage81/Slope81.lean) gives $2.665bkP<wP+10k$.
Using $k\ge1$ and $P\ge34.5$ gives $w>1678.6$.
The growth estimate of [stage 80](../stage80/README_ETAPA80.md) yields

$$
 d>\exp(\sqrt w-4)+0.98w,\qquad
 H=\log d>36.97,\qquad w<(H+4)^2 .
$$

If $p\le3^{30000000}$, then $\log P\le17.4$ and
$t\le30000000(H+4)^2$. Substituting these into
[variableAll79](../stage79/Variable79.lean) would give

$$
 d<2250000000(H+17.4)^2(H+4)^2<\exp(H)=d.
$$

The second inequality follows by bounding each of the four linear
factors by its value at $36.97$ times $\exp((H-36.97)/4)$.
The exact valuation uses [valuations79](../stage79/Main79.lean).

Two **conditional** conclusions are separate from these bounds.

* With the same inverse assumptions, [noScoped84](Range84.lean)
  rules out the branch under [scope80](../stage80/Range80.lean).
  Its external alternative is the explicit
  [MatveevQThree78](../stage78/PrimeMatveev78.lean) premise. In fact
  the stage 81 bound $bk\le210$ already contradicts $b\ge630$.
* Under the four archived estimates in HeightsInputs850, if
  $a\le c$ or $p>970000000000000$, [heights84](Range84.lean)
  forces $d<b$ and $a\le c$. In the inverse orientation the new lower
  bound on $d$ contradicts the archived upper bound $d<10^{15}$.
  When $a\le c$ and $b<d$ the archived upper bound $b<500$ suffices.
  Parity rules out $b=d$.

Neither external premise is established by this stage.

## 6. A limitation of fixed congruences

[Escape84](Escape84.lean) gives an explicit example for the current
period. With $A=D=1$, $B=R=0$, $U=10$, take $y=1$.
If $\ell-1\mid M$ with $13\nmid M$, then $3^{13}-1$ cannot vanish at
a prime $\ell\ge5$, since the order of 3 would divide both 13 and $M$.
This row passes the field tests and the restrictions on $U$.
Its gcd is outside the search.

The stronger [arbitraryModulus84](AnyModulus.lean) works for **every
fixed positive modulus $N$**, including powers of 2 and 3. There are
arbitrarily large multiples $M$ of 1330560 and $0<U<M$ with
$U\equiv2\bmod8$, $U\equiv1\bmod3$, such that for every $n,k\ge1$
there are units $x,y$ modulo $N$ satisfying

$$
 2^{M+1}x^M+1\equiv3y,\qquad
 8x^{Mn+1}+1\equiv3^{Mk+U+3}y^3\pmod N.
$$

Here $b=M$ and $d=Mn+1$, so $\gcd(b/6,d)=1$ and $L\mid b/6$.
Thus the **same exponent pair** passes the new gcd restriction too.
The witnesses are residue classes. The construction provides no
integer solution to the two equalities.

To construct them write $N=2^h o$ with $o$ odd. Take $M\ge h$ divisible
by both totients and by 1330560. Write $M=24\cdot2^i v$ with $v$ odd.
[chooseShift84](Barrier.lean) uses $U=12v-2$, so $\gcd(U+3,M)=1$.
Put $T=Mk+U$ and $t=T+3$.

* On the [odd part](OddWitness.lean) take $y=1$ and
  $x=(3^t-1)/8$ in the residue ring. A common prime divisor of
  $3^t-1$ and $o$ would force the order of 3 to divide both $M$
  and $t$, hence to be 1. This is impossible for an odd prime.
* On the [power of two](EvenWitness.lean) take $y=3^{-1}$ and
  $x=(3^T-1)/8$. This quotient is an odd integer because
  $3^T\equiv9\bmod16$.
* Euler's theorem gives the required powers locally. The Chinese
  remainder theorem combines both pairs of residues.

Any finite list of fixed congruence moduli can be replaced by their
least common multiple. Testing just the original two equations on units
at those moduli and the listed exponent restrictions cannot settle the
whole branch. Further restrictions depending on the solution, such as
the exact valuation at its own prime $p$, remain available.

## 7. Reproduction and trust

Use Lean 4.24.0, Mathlib v4.24.0, Python 3 and the Lean C toolchain
on Linux. Unpack [the stage 29 archive](../research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip).
Pass the directory containing Finitud850.lean. Run the scripts from a
Mathlib environment with absolute search paths.

    lake env bash /path/to/repo/stage84/verify84.sh /path/to/Residuo15_850
    lake env bash /path/to/repo/stage84/verifyBarrier.sh

The [main verifier](verify84.sh) uses a fresh directory, checks the
Lean version, rebuilds the project sources and audits each public theorem.
The [recorded run](verification.log) used `--reuse` for 136 older
dependencies of Range84. It rebuilt all 18 earlier project modules used
by the central argument, including Finitud850, and all 42 new modules.
Without `--reuse` the script also rebuilds those 136 dependencies.
Set JOBS to control parallelism. The recorded run used six workers.

There are 71 public results in this audit. Of these, 27 use
`Lean.ofReduceBool` and `Lean.trustCompiler` in addition to the
standard axioms. The direct calls of `native_decide` are the exceptional
base check, the 16 projective computations and [count84](Divisors84.lean).
The last count is independent of the derivation of the bound.
[ofChecks84](Main84.lean) isolates the implication with the two
computational obligations explicit. It uses standard axioms only.
The shared libraries for evaluation are built entirely from Lean's
generated C. No C++ output enters a Lean proof.

The [separate verifier](verifyBarrier.sh) checks four additional modules
for the arbitrary-modulus result. All six of their public theorems use
only the standard axioms. See [the standalone audit](barrier-verification.log).

For the two numerical diagnostics, run the following in this directory.

    lake env bash traceAux.sh
    g++ -std=c++17 -O3 -pthread crosscheck84.cpp -o crosscheck84
    ./crosscheck84 > actual.csv
    diff -u crosscheck84.csv actual.csv

[TraceAux.lean](TraceAux.lean) prints the base followed by the four
row counts for each of the 91 primes. [crosscheck84.cpp](crosscheck84.cpp)
regenerates the auxiliary primes by trial division and constructs its own
enumeration of sixth powers. The [CSV](crosscheck84.csv) records the
ten levels for each of the 16 choices and the final shift filter.

