# Stage 90 — A prime cutoff and the finite projective test at b = 6

Take primes $p\ge5$, $q\ge11$, natural exponents $a,c\ge3$,
$b,d,t,r\ge1$, $6\mid b$, $u\ge3$ odd, and assume

$$
2^a p^b+1=3^r q,\qquad 2^c p^d+1=3^t q^u,\qquad t>2u .
$$

Write $P=\log p$ and $w=t\log 3/P$. Whenever the Lean statement
assumes membership in the archived family `Family850`, it also requires
$d\ge5$. This is automatic for $b<d$.

## 1. Verified lower bound for p

`Stage90.floor17_90` and `Stage90.logFloor17_90` in `Prime90.lean`
prove $p\ge24440000$ and $P\ge17$ under `Family850` and $w<6250$.
There is no comparison of the two binary exponents, no restriction to
$b=6$ and no requirement that $3\mid u$.

Indeed `Stage87.floor87` first yields $p\ge40000$. If $p\mid t-u$,
the archived `positive_core` gives $p^{6250}<3^{t-u}\le3^t$, which
contradicts the width bound. Otherwise the same theorem gives

$$
\min(b,d)\le v_p(3^{p-1}-1).
$$

Thus every candidate satisfies $3^{p-1}\equiv1\pmod {p^3}$.
`Wheel90.lean` checks the 12,200,000 odd integers from 40001 to
24439999, skipping those sharing a factor with the product of the
odd primes up to 43. The proof shows that no prime in the target range
can be skipped. It uses the binary modular powering function from
stage 83, first modulo $p^2$ and then modulo $p^3$ for square hits.
The table is checked using Lean's `native_decide`, so this result uses
`Lean.ofReduceBool` and `Lean.trustCompiler`.

An independent Python check uses a sieve of Eratosthenes and Python's
modular powers. It tests 1,528,872 primes. The unique square hit is
1006003 and the cubic hit list is empty.

## 2. Scope of the projective test

In addition assume $b=6$, $d>6$, $3\mid u$ and $u\ge9$.
The earlier `Stage88.orientation88` gives the last ordering and
lower bound on $u$ from the original equations when $3\mid u$.
Here the projection takes those inequalities as explicit hypotheses.

* `Stage90.project90` in `Project90.lean` proves that $t<40320$
  forces an admissible row at every positive period divisible by 36.
* `Stage90.directWidth90` exposes the bound $w<266$ for $a\le c$,
  $b<d$. Along with `Stage89.smallBounds89` for $c<a$ this proves
  `Stage90.boundedShift90`. For any $b<d$, $p\le3^{32}$ forces $t<40320$.
* `Stage90.ofProject90` deduces **$p>3^{32}$ and $t\ge40320$** from the
  absence of rows at $M=588107520$. This last theorem is conditional.
  The C++ computation below checks the finite premise separately. Lean
  checks the reduction and implication using only standard axioms.
  No C++ output is imported into Lean.

The computation covers every $d>6$ and both orientations of $a,c$.
It does not exclude larger $t$ at larger primes, nor does it address the
remaining cases of the general Erdős problem.

## 3. Exact reduction

Stage 89 gives $9\le u<4410$. Odd multiples of three are exactly
$u=9,15,\ldots,4407$ here, a total of 734 exponents.
The archived algebraic reduction gives $r=1$, $a\bmod6\in\{1,5\}$,
$d\bmod6\in\{1,5\}$, $t$ odd and $\gcd(t,u)=1$.

**No exceptional characteristics are omitted.** We only test primes
$5\le\ell<40000$. In the direct orientation $a\le c$,
`Stage89.dirStrip89` gives $p\ge40000$. For $c<a$ and $p\le3^{32}$
use $w<1260$ and `Stage87.floor87`. For $p>3^{32}$ the same cutoff
is immediate. The archived algebraic reduction gives $q>2^{17}$.
Thus $\ell$ can equal neither $p$ nor $q$. The stronger prime cutoff
of section 1 is unnecessary here.

Write $a=6j+A$ and $T=t-u$. At a period $M$ put
$D=d\bmod(M/6)$ and $R=(c-jd)\bmod(M/6)$. For every auxiliary prime
with $\ell-1\mid M$, use $y=2^j p$ locally. Then

$$
 X=1+2^A y^6=3q,\qquad z=3^T X^u-1=2^c p^d,\qquad
 z^6=64^R y^{6D}\pmod\ell.
$$

All of $y,X,z$ are nonzero. A row is allowed to use a different $y$ in
each field. The power identity survives reduction of $D,R$ modulo
$M/6$ and of $T$ modulo $M$, as proved by `Stage90.reduceD90`.

The C++ test generates the primes by trial division. In each field
it finds a primitive root $g$ by checking the proper divisors of
$\ell-1$. Put $h=(\ell-1)/\gcd(\ell-1,6)$. The possible $y^6$ are
exactly $g^{6i}$ for $0\le i<h$. A table of successive powers of $g$
turns the comparison into

$$
 \log_g z\equiv R\log_g2+Di\pmod h.
$$

The zero tests for $X$ and $z$ precede this comparison.
For $h\le84$, the program caches the admissible pairs
$(D\bmod h,R\log_g 2\bmod h)$ for each $A,u,T\bmod(\ell-1)$.
Larger fields are scanned directly.

At period 6 the seed uses $D=R=0$ and $T\bmod6\in\{2,4\}$.
At a step $M\to fM$ add every digit from 0 to $f-1$ times $M/6$
to each of $D,R$ and times $M$ to $T$. Fields already tested remain
valid because their group orders divide the previous period.
At each new period $N$ retain only odd $D$ and, when $3\mid N/6$,
require $3\nmid D$. The other necessary conditions are $T$ even,
$3\nmid T$, $\gcd(u,T,N)=1$ and existence of a nonnegative lift
$T+kN$ in the interval $(u,40320-u)$. Testing the largest such lift
below the upper endpoint suffices. The gcd test is deliberately weaker
than $\gcd(u,T)=1$, so every genuine row passes. Once $N>40320$,
the representative of $T$ must be the actual difference. In particular
the formal local choice $A=R=y=1$, $T\equiv1-u\pmod N$ can no longer
pass the interval test.

## 4. Counts and reproduction

The CSV has one row for each of the 734 exponents. Each entry counts
surviving tuples $(A,D,R,T)$ at that period. Cumulative field counts
are the numbers available, including those after the search has emptied.

| Period | Fields | Values of u | Tuples |
|---:|---:|---:|---:|
| 24 | 3 | 734 | 41,104 |
| 48 | 4 | 734 | 159,284 |
| 240 | 9 | 734 | 2,083,564 |
| 720 | 13 | 734 | 8,410,594 |
| 5040 | 25 | 734 | 14,025,186 |
| 15120 | 34 | 734 | 9,110,210 |
| 166320 | 57 | 734 | 123,940 |
| 332640 | 66 | 730 | 20,000 |
| 665280 | 75 | 497 | 2,818 |
| 1330560 | 85 | 64 | 176 |
| 2661120 | 89 | 32 | 124 |
| 34594560 | 138 | 0 | 0 |
| 588107520 | 197 | 0 | 0 |

All branches terminate by the penultimate period. The final period
is retained to match the explicit conditional Lean statement. Every
possible row there would reduce to a row at the preceding period.

Use the stage verifier with Lean and Mathlib 4.24.0 for the three
Lean modules. For a separate run with all earlier dependencies on
`LEAN_PATH`, copy the modules and `Engine83.lean` into a fresh build
directory, include that directory first in `LEAN_PATH` and run

    lean -c Engine83.c -o Engine83.olean Engine83.lean
    lean -c Wheel90.c -o Wheel90.olean Wheel90.lean
    leanc -DLEAN_EXPORTING -O3 -shared -fPIC Engine83.c Wheel90.c -o libWheel90.so
    lean --plugin=./libWheel90.so -o Prime90.olean Prime90.lean
    lean -o Project90.olean Project90.lean

The plugin only accelerates Lean-generated code. The run of
`Prime90.lean` with that plugin took about 46 seconds.

Run the independent checks from the directory containing the C++ files.

    python3 check_prime90.py
    g++ -std=c++17 -O3 TestField.cpp -o TestField
    ./TestField
    g++ -std=c++17 -O3 crosscheck90.cpp -o crosscheck90
    ./crosscheck90 > reproduced.csv
    diff -u crosscheck90.csv reproduced.csv

The Python check took about 7 seconds. `TestField.cpp` uses direct
enumeration of sixth powers to compare the optimized field predicate
on 31,520 deterministic sampled inputs across all 197 fields.
This is a diagnostic sample. Only `crosscheck90.cpp` performs the
complete search. It returns a nonzero exit status if a final row
survives. The entire search took about 212 seconds using four parallel
processes in the original environment. The equivalent four-way run in
Bash uses inclusive lower endpoints and exclusive upper endpoints.

    ./crosscheck90 9 1113 > part0.csv & p0=$!
    ./crosscheck90 1113 2217 > part1.csv & p1=$!
    ./crosscheck90 2217 3321 > part2.csv & p2=$!
    ./crosscheck90 3321 4410 > part3.csv & p3=$!
    wait "$p0" && wait "$p1" && wait "$p2" && wait "$p3"
    awk 'FNR==1 && NR!=1 {next} {print}' part{0,1,2,3}.csv > reproduced.csv
    diff -u crosscheck90.csv reproduced.csv
