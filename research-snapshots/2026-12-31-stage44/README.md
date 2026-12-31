# Stage 44 — Cap-adaptive projective sieve for u = 5, 7

Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT), 2026-12-31.
Builds on merged Stage 43 (PR #141).

**Results.** A generic, formally verified projective sieve and chart-lifting
theorem; rational reconstruction via Legendre's theorem using the absolute
cap b,d < 10^12; and two new independently certified projective class
exclusions for the descending quintic and septic branches. Neither whole
branch is closed. No claim to solve Erdős #850.

## 1. Local arithmetic

We use the exact equations

    2^a p^b + 1 = 3q,
    2^c p^d + 1 = 3^t q^u,

with primes p,q, u <= t, gcd(a,b)=gcd(c,d)=1, T=t-u divisible
by 8 and gcd(T,u)=1. These are the previously recorded descending
conditions (Baja23/Descenso23); the concrete Plan below requires
p,q >= 100000000. For arbitrary local primes ell the generic theorem
requires only ell>3, ell<p,q.

For a primitive projective representative (R,S) and a modulus M, assume

    b S = d R (mod M).
    J + S a = R c (mod M).

For every auxiliary prime ell with ell-1 dividing M, put X=2^a p^b
and x=X mod ell. The equations imply

    1 <= x <= ell-2,
    y = (3^T (x+1)^u - 1) mod ell != 0,
    y^R = 2^J x^S (mod ell).

The bounds on x follow because neither p nor q nor 2 nor 3 is ell.
Elimination of p is by Fermat and the projective congruence, not by
assuming bS=dR as integers. Primitivity of the two exponent pairs implies
gcd(J,gcd(M,R*S))=1. These facts are checked in Core44 and Sieve44.
Correct44 and General44 prove soundness of the entire digit-lifting
checker. In particular sieveCorrectFor accepts an arbitrary list of
levels and auxiliary primes satisfying its explicit divisibility and
primality predicate. Neither the old determinant filter nor the old
binary-digit condition is needed for the two new exclusions.

The executable local test precomputes modular-power arrays. Its
binary powering algorithm has a Lean proof (mpow_correct); no C++ or
external search is trusted by the Lean certificates.

## 2. A projective refinement has at most k+1 children

Write g=gcd(b,d), B=b/g, D=d/g; gcd(B,D)=1, 0<D<B<10^12.
For any positive period m define

    A=gcd(B,m), r=m/A, v=B/A,
    z=(v^-1 D) mod r.

Here v is invertible modulo r even if B is not invertible modulo m.
Chart existence is proved in Adaptive44. General44 proves the existence
of a primitive representative (A,S) with S mod r=z and
B*S = D*A (mod m), by lifting the residue unit v from ZMod r to ZMod m.
The generic chartSurvives links this representative to the certified
local sieve for any valid plan, including the unreduced exponents b,d.

If k is prime, pass from m to mk. The new gcd A' either equals A
or A*k, because A divides A' and A' divides A*k. The chartStep theorem
proves that the only possibilities for the new label are

    A'=A,  r'=rk, z'=z+i*r, 0<=i<k;
    A'=Ak, r'=r,  z'=(k*z) mod r.

Thus there are at most k+1 children, as opposed to a two-coordinate
k^2 lift. If A'>=10^12 then the child is impossible (chartPrune).
Some of these prospective children can also be discarded on
primitivity. The exact local predicate can be applied at every node,
with special primes chosen for that node. This is a coverage theorem,
not an assertion that all children have been explored.

## 3. Absolute cap and Euclidean reconstruction

Set H=10^12. For two bounded primitive slopes, slopeUnique proves

    B S = D R (mod M), M >= H^2,
    0 < D < B < H, 0 < S < R < H

implies (B,D)=(R,S). Indeed both cross-products are below M.
This is the key distinction from a fixed-modulus sieve without a cap.

For reconstruction in a chart, once M>2*H^2, r=M/A>H, so

    D=(v*z) mod r, k=floor(v*z/r), B=A*v.
    v*z-r*k=D>0.

Since gcd(B,D)=1 implies gcd(k,v)=1, and 2Dv<r follows from
2DB<2H^2<M, we have

    |z/r - k/v| = D/(rv) < 1/(2v^2).

Legendre's theorem (Mathlib, Real.exists_rat_eq_convergent) proves k/v
is a convergent of z/r. Recover44 formalizes this inequality and
invokes that theorem. Therefore, for a given terminal chart, exact
Euclidean continued fractions suffice to recover its at most one
bounded primitive slope or to rule it out; no search over 10^12
multipliers is required. The executable recover.py is an independent,
simple implementation of the chart-lift and finite Euclidean algorithm;
the Lean theorem supplies the mathematical completeness argument,
not a formal proof about the Python interpreter.

A usable period is

    M* = 62605927448064000 * 31 * 37 * 41 * 43 * 47
       = 5950165448152313676288000 > 2*10^24.

The five new prime factors can be introduced with auxiliary primes
311,149,83,173,283, all <10^8, whose periods divide M*.
The preceding period is the common850 of Stage 23. The concrete
665280 period below also divides M*. The capChart theorem explicitly
connects this reconstruction to Stage 43's weighted Matveev cap,
using the stated published Matveev specialization as a hypothesis.
No bound on c, nor an approximation obtained by fixing p, is used.

## 4. Actual new exclusions at M=665280=60480*11

In Results44 the native Lean checker proves:

| u | R | S | Excluded congruence (mod 665280) |
|---|---:|---:|---|
| 5 | 20790 | 29 | 29 b = 20790 d |
| 7 | 20790 | 17 | 17 b = 20790 d |

These exclude entire classes, not just b=20790,d=29 or d=17.
The plan first uses the 45 primes of the earlier modulus 60480,
then 30 additional primes whose periods divide 665280 (75 total).
All primality and period conditions are checked by planValid.
The new factors and primes do not depend on p.

For comparison, oldRepresentative5 and oldRepresentative7 verify the
following witnesses to the earlier modular sieve at period 60480
(with the earlier representative and the local predicates):

| u | R_old | S_old | J_old | T_old |
|---|---:|---:|---:|---:|
| 5 | 1890 | 23 | 20863 | 20352 |
| 7 | 1890 | 19 | 36713 | 46848 |

Each satisfies all 45 local tests and primitive conditions, T=0 mod 64
and J not 0 modulo 5 or 7, so the former two digit/determinant checks
are vacuous on these witnesses. The determinant coprimality gcd(J,R)=1
and the projective reduction from the new representatives are also
verified. These are modular witnesses only; they need not lift to
solutions of the Diophantine equations or survive all other prior
research filters. The result is a strict improvement of this
particular projected sieve, not a count of all new remaining candidates.

## 5. Formal verification

Lean 4.24.0, Mathlib 4.24.0. With Stage 43 and its prior imports on
LEAN_PATH, compile in this order:

    Core44.lean
    Sieve44.lean
    Correct44.lean
    Results44.lean
    Recover44.lean
    Adaptive44.lean
    General44.lean
    Old44.lean

Recover44 imports Mathlib.NumberTheory.DiophantineApproximation.Basic.
Compile that standard dependency if not present in the Mathlib cache.
The large but finite calculations in Results44 take longer than the
algebraic lemmas. All eight modules were compiled locally.
See verification.log for axiom reports. No sorry or new axioms; finite
native_decide checks use Lean.ofReduceBool and Lean.trustCompiler,
while the abstract local/projective/refinement/reconstruction theorems
depend only on propext, Classical.choice, Quot.sound (or a subset).
The external Matveev hypothesis in capChart is explicit.

    python3 recover.py

The sample round trip includes B=999999999996, D=219523429811, near the
absolute cap.

## 6. Remaining objective

Start from the surviving 60480 charts of Stages 24-26, refine only
survivors by prime factors, use the generic local test with additional
auxiliary periods and prune with the height restrictions. Once a chart
has sufficient period (with an earlier threshold if a smaller height
bound is known), perform Euclidean reconstruction and test any recovered
slope further using the simultaneous p and q divisibilities. The
number of initial charts and subsequent possible children is still
large. A complete certified coverage of all terminal charts with zero
survivors is missing. In particular, two concrete exclusions are not
a proof of the complete u=5 or u=7 branches.
