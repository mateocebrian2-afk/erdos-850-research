# The normalized period screen for b = 6 and u = 3

The Lean file `Normalized82.lean` proves that every member of the family
with the stated lower bound on $p$ satisfies the local equations. It also
proves `Stage82.periodFilter82` conditional on `Stage82.screen82`.
The accompanying C++ program verifies this finite premise externally.
The computation has no input files.

## The local equations

The defining equations in this branch reduce to

$$1+2^a p^6=3q,\qquad 1+2^c p^d=3^t q^3.$$

Write $a=6j+A$, $U=t-3$, $R=c-jd$.
For each auxiliary prime $5\le\ell\le500000$ both $p$ and $q$ are units.
Set $y=2^j p$ in $\mathbf F_\ell$. Then $y\ne0$ and
$1+2^Ay^6=3q\ne0$, and necessarily

$$\left(3^U(1+2^Ay^6)^3-1\right)^6=2^{6R} y^{6d}.$$

Taking sixth powers allows $D=d\bmod(M/6)$ and $R\bmod(M/6)$ to be used
whenever $6\mid M$ and $\ell-1\mid M$. Reduce $U$ modulo $M$.
Lean uses the nonnegative representative
$(c+(M-1)jd)\bmod(M/6)$ for $R$. By the earlier algebraic reduction,
$A\in\{1,5\}$, $\gcd(D,6)=1$, and $U$ is even with $3\nmid U$.
All the moduli below are multiples of 36.

## Exhaustiveness and field arithmetic

For each $A$ the program enumerates all initial triples modulo
$(6,6,36)$ with those restrictions. The successive values of $M$ are

$$36,180,360,2520,5040,15120,166320,332640.$$

An increase from $M$ to $fM$ gives exactly $f^3$ lifts per triple. Add
$iM/6$ to $D$, $jM/6$ to $R$ and $kM$ to $U$ independently, for
$0\le i,j,k<f$. Previously tested fields have the same values of
$6D,6R,U$ modulo $\ell-1$ on every lift. A failed triple therefore
has no admissible lifts. Only new auxiliary fields are tested.
The program verifies primality by trial division.

For a new field write $n=\ell-1$ and $s=\gcd(n,6)$. The program searches
for a generator $g$ by computing its order. It suffices to test
$y=g^j$ with $0\le j<n/s$, since both sides of the equation only
depend on $y^6$. In the fast implementation the two outer sixth powers
are compared by taking $s$-th powers. Indeed two nonzero elements have
equal sixth powers exactly when their ratio has order dividing $s$.
The same comparison holds when either side is zero. The lookup tables
cache $(1+2^Ay^6)^3$, $y^{sD}$, $3^U$, $2^{sR}$ and $x^s$.
The `DIRECT` variant uses literal sixth powers and native remainders.
All products of field representatives fit in 64 bits, and the largest
exponent index $6D$ is less than $166320\cdot31$.

## Reproduction

Run in a writable directory containing the source and, optionally,
the reference log and CSV. Output files use fixed names, so keep reference
files separately when comparing.

```sh
c++ -std=c++17 -O3 -fopenmp period82.cpp -o period82
mkdir -p fast direct
(cd fast && OMP_NUM_THREADS=4 ../period82 >period82.log)
c++ -std=c++17 -O3 -fopenmp -DDIRECT period82.cpp -o period82_direct
(cd direct && OMP_NUM_THREADS=4 ../period82_direct >period82.log)
cmp fast/period82.log direct/period82.log
cmp fast/period82.csv direct/period82.csv
```

Omit `-fopenmp` for serial execution. The final line of a successful
log is `PASS Stage82.screen82`. A failing check exits with nonzero status.
Each entry of the form `prime:count` records the survivors after imposing
that prime. The CSV lists the complete surviving quadruples for $M=332640$.

## Results

| $M$ | $A=1$ | $A=5$ |
|---:|---:|---:|
| 36 | 16 | 36 |
| 180 | 322 | 690 |
| 360 | 1018 | 1798 |
| 2520 | 5946 | 10386 |
| 5040 | 3286 | 5228 |
| 15120 | 4054 | 2560 |
| 166320 | 19928 | 58 |
| 332640 | 60996 | 0 |

At $M=332640$ all surviving triples have $A=1$, $U\equiv-2\pmod{1680}$,
$\gcd(U,M)=2$ and $R\equiv1\pmod{210}$. The projection onto $R$ is

```
1 4621 9241 13861 15121 17641 18481 20791 23101
27721 32341 36961 41581 42841 45361 46201 48511 50821
```

| $U$ | $\gcd(U+2,M)$ | triples |
|---:|---:|---:|
| 18478 | 18480 | 2 |
| 55438 | 55440 | 106 |
| 90718 | 30240 | 2 |
| 105838 | 15120 | 2 |
| 110878 | 110880 | 114 |
| 166318 | 166320 | 22392 |
| 184798 | 36960 | 2 |
| 221758 | 110880 | 174 |
| 257038 | 15120 | 2 |
| 272158 | 30240 | 2 |
| 277198 | 55440 | 80 |
| 332638 | 332640 | 38118 |

In particular $\gcd(U+2,M)\ge15120$. The gcd need not be a multiple of
15120. The separate projections do not assert independence.

Finally start again from the 19928 rows with $M=166320$ and $A=1$.
For every prime $13\le L\le31$, lift to $ML$ subject to $L\mid U$.
Since $\gcd(M,L)=1$, exactly one of the $L$ lifts of $U$ works.
The program tests all $L^2$ lifts in $D,R$.

| $L$ | first field leaving zero triples |
|---:|---:|
| 13 | 8581 |
| 17 | 14281 |
| 19 | 225721 |
| 23 | 36433 |
| 29 | 133981 |
| 31 | 122761 |

This proves computationally that $U=t-3$ has exactly one factor of 2
and no odd prime divisor below 37. The finite screen does not decide
the existence of solutions for the surviving triples.

## Additional restrictions on the neighboring exponent

[Lifts82.lean](Lifts82.lean) encodes four further implications as
`lifts82`. The verifier [lift82.cpp](lift82.cpp) recomputes
the 19928 rows for $A=1$ at $M=166320$ from scratch. Every implication
has antecedent $A=1$, so $A=5$ needs no further work here. The first
test uses $L=13$. Lift $D,R,U$ separately through all $L$ choices and
retain only possible counterexamples to $U+2\equiv0\bmod(55440L)$.
For $L=17,19,23$ the extra antecedent is $55440\mid U+2$. This
constraint is preserved under lifting since $55440\mid M$.
The program groups rows by the lift index of $D$ and tests all new
fields with $\ell-1\mid ML$ and $\ell-1\nmid M$. Such $\ell-1$ must
be divisible by $L$ since $L$ is prime and coprime to $M$.

| $L$ | Starting potential counterexamples | Left at $ML$ | Final modulus | Last field tested |
|---:|---:|---:|---:|---:|
| 13 | 40443052 | 0 | 2162160 | 48049 |
| 17 | 91351744 | 0 | 2827440 | 22441 |
| 19 | 128374488 | 10 | 6320160 | 114913 |
| 23 | 229920328 | 0 | 3825360 | 478171 |

For 19 the ten survivors give 80 lifts at $2ML$. All fail. A test at
$2ML$ implies the tests at $ML$ after reduction, so the implication
for 19 has modulus $6320160$. See the complete [log](lift82.log).
All quantities $6D$, $6R$, $U$ used in these additional runs are
below $6320160$.

For an actual solution with $A=1$, the test at 13 gives
$720720\mid T+2$. It supplies the common antecedent for the three
other tests. As $T+2=t-1$, Lean combines the coprime factors to give

$$
720720\cdot17\cdot19\cdot23=5354228880\mid t-1.
$$

This also gives $t\ge5354228881$. If $p\le3^{1000000}$, then
$\log p\le1000000\log3<2^{21}$, so
$\max(1296,(20+3.45\log\log p)^2)\le5000$. The unconditional
[shift80](../stage80/Shift80.lean) would imply $t<5000000000$.
This proves the first prime bound without invoking Matveev. With
scope80 the stronger inequality $3^t<p^{720}$ gives the second bound.

## Reproducing both finite premises

From the repository root run

    bash stage82/verifyFields82.sh
    DIRECT=1 bash stage82/verifyFields82.sh

Set OPENMP=0 for a compiler without OpenMP. The script runs both
programs in temporary storage, compares the full logs and checks
the digest of the 60996-row CSV. The two variants share the lifting
and enumeration code. Their agreement checks the implementation of
the field computations. It does not constitute a Lean certificate.
