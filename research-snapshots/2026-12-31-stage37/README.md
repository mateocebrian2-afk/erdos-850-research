# Stage 37 — Cubic Padé reduction and the two prime intervals

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).
Builds on Stage 36. Date: 2026-12-31.

**Status:** The classical argument below derives the required Padé certificate
from explicitly stated standard identities and classical explicit prime bounds.
It excludes every descending exponent divisible by 3 (in particular 3 and 9)
if all preceding reductions hold. The Lean results are deliberately stated
with the Padé certificate as an explicit hypothesis; the construction of
the general certificate is NOT yet fully formalized. This is not a Lean
proof of the exclusion, and is not a solution of Erdős #850. Independent
review of the new classical argument is welcome.

## 1. Previous input and target

In the descending family `Baja23 p q a b c d t u` we already have
(2^c p^d+1=3^t q^u), gcd(t,u)=1, u≥3, 3^t<q, b≥1002,
c>26bu, and the coupled logarithmic bound (Copla27):

    u log q + ((t+u)/2) log 3 ≤ c log 2.

Thus c>78156. Stage 36 reduced the descending family to u in {3,5,7,9}.

Suppose 3|u, write u=3m, t=3h+r. Coprimality implies r=1 or 2.
Let Y=3^h q^m. Modulo 2^c we have
3Y³=1 if r=1, and 9Y³=1 if r=2. In the latter case X=-3Y satisfies
X³=-3. In the former, we use the inverse cubic relation directly.

For j with 3j≤t+1, the earlier coupling and t log 3<log q give

    (21/8)(m log q+j log 3)
      ≤ (7/8)u log q+(7/8)(t+1) log 3
      ≤ u log q+((t+u)/2) log 3 ≤ c log 2.

For the second inequality use (3/8)t log 3≤(u/8)log q and
7/8≤u/2. Hence both relevant integers satisfy

    log(|X|+1) ≤ (8c/21+2) log 2,

with X=Y in the inverse cubic congruence. General37.lean checks this
bound (height3m) and the conversion of the two modular relations.

## 2. Padé polynomials; a strictly nonzero consecutive determinant

Use δ=1/3 and z=128/125. In the following binomial coefficients,
nonintegral top arguments have their usual falling-factorial definition.

    A_n(Z) = Σ_{k=0}^n (-1)^k binom(n+δ,k) binom(2n-k,n) Z^k,
    B_n(Z) = Σ_{k=0}^n (-1)^k binom(n-δ,k) binom(2n-k,n) Z^k.

The formal series relation is

    A_n(Z) - (1-Z)^δ B_n(Z) ∈ Z^(2n+1) Q[[Z]].

Here Z is a formal variable, not the integers. To check the identity
take the coefficient of (-Z)^j for 0≤j≤2n. It is enough to prove

    Σ_k binom(n-δ,k) binom(2n-k,n) binom(δ,j-k)
      = binom(n+δ,j) binom(2n-j,n).

The sum ranges over 0≤k≤min(n,j). For n≥1, divide by
binom(2n,n)binom(δ,j). The left side becomes the terminating balanced
hypergeometric sum

    _3F_2(-j,-n+δ,-n; -2n,1+δ-j; 1).

Pfaff–Saalschütz (NIST DLMF 16.4.3) gives
(-n-δ)_j(-n)_j/[(-2n)_j(-δ)_j]. Multiplying the two prefactors back
yields the asserted coefficient, including zero for n<j≤2n.
All denominator factors in these finite sums are nonzero.
The case n=0 is immediate.

It follows that the polynomial A_n B_(n+1) - A_(n+1) B_n is divisible by
Z^(2n+1); it has degree at most 2n+1. Its leading coefficient is nonzero:
the ratio of leading coefficients of A_n/B_n is
Π_{i=1}^n (i+δ)/(i-δ), strictly increasing with n. Thus the
determinant is a nonzero constant times Z^(2n+1), not just an
asymptotic nonvanishing claim. In particular it is nonzero at z.

## 3. Integral coefficients and a two-interval common divisor

Let D_n=3^(n+v_3(n!)). For every k≤n, the denominators of the
generalized binomials divide D_n. Indeed at any prime l≠3 the
numerator progression of length k and step 3 contains at least
floor(k/l^a) multiples of l^a for every a≥1. This covers the full
l-part of k!. At 3 the denominator is exactly 3^(k+v_3(k!)),
which divides D_n. The same argument for δ alone shows all binomial
series coefficients have odd denominators.

Define the squarefree odd integer

    G_n = Π_{n<p≤3n/2, p prime} p
          · Π_{n/2<p≤3n/5, p prime} p.

Claim: for n≥5583, G_n divides every coefficient of each of D_n A_n
and D_n B_n.

For clarity fix p in either interval. In the first interval p>n;
in the second interval write n=p+r with 2p<3r and r<p. More
generally set r=n mod p. In both intervals 2p<3r, r<p, since
equality 2p=3r would imply p=3. In particular p≥5. Write
k=mp+l with 0≤l<p. Since 2n<4p<p², the factorials of
all integers ≤2n contain at most their first Legendre term.
The denominator 3^k k! has p-valuation m.

* If l≤2r-p, then p divides binom(2n-k,n) by the
  first Legendre term: writing n=ap+r, one has
  floor((2n-k)/p)=2a-m+1, floor(n/p)=a,
  floor((n-k)/p)=a-m. Their difference is 1.
  The arithmetic progression already supplies m factors of p.
* Otherwise l>2r-p. In each progression 3n±1-3i (0≤i<k),
  every full block of p indices has a multiple of p.
  The final partial block also contains one: in the residual
  progression 3r±1-3i, choose a∈{1,2} with a p≡±1 (mod 3).
  Then i=(3r±1-a p)/3 is an integer satisfying
  0≤i≤2r-p<l. The inequalities follow from 3r≥2p+1.
  Thus the progression contributes at least m+1 p-factors.

In either case there is at least one p-factor after cancellation
of the denominator; D_n is a power of 3, so does not interfere.
Since the primes are distinct, the entire product divides the
integer coefficients. Gcd37.lean checks the first interval's witness and coefficient divisibility.
Second37.lean verifies the second interval, with the carry and the
simultaneous two-factor witness. Product37.lean proves fullCommon,
the divisibility by the entire product for arbitrary integral scaled
coefficients satisfying the two exact coefficient equations.

Define integral pairs

    P_n = 5 D_n 125^n A_n(z) / G_n,
    Q_n =   D_n 125^n B_n(z) / G_n.

The determinant of consecutive pairs is nonzero by section 2.

## 4. Modular accuracy without analytic p-adic convergence

Work in the ring of rationals with odd denominator, or its reduction
modulo 2^c. Let F_n(Z) be the truncation through degree 2n of
(1-Z)^(1/3). The binomial-series coefficients have odd denominators
by section 3. The binomial identity (or formal Vandermonde) gives
F_n(Z)^3 ≡ 1-Z modulo Z^(2n+1). Section 2 gives the analogous
congruence A_n(Z) ≡ F_n(Z) B_n(Z).

Since z=2^7/125, evaluating implies, whenever c≤14n+7,

    R_n := 5 F_n(z) satisfies R_n³ ≡ -3 (mod 2^c),
    P_n ≡ R_n Q_n (mod 2^c).

Multiplication by the rational D_n 125^n/G_n preserves these
congruences, as its denominator is odd. The cube map on odd
residues modulo 2^c is injective: if two cubes are equal then
the second factor in their difference of cubes is odd, so their
difference is divisible by 2^c.

Consequently any X with X³≡-3 satisfies P_n-X Q_n≡0.
If instead 3Y³≡1, then (Y R_n)³≡-1, and Y R_n≡-1.
Consequently Y P_n+Q_n≡0. These congruences are in ordinary
integer arithmetic once P_n,Q_n are known integral.

## 5. Real height — cancellation via Jacobi polynomials

An alternating-coefficient triangle bound would be too costly.
By Vandermonde expansion,

    125^n A_n(128/125)
      = Σ_k binom(n+δ,k) binom(n-δ,n-k) (-3)^k 125^(n-k)
      = (-128)^n P_n^(δ,-δ)(-61/64),

where the polynomial on the right is the usual Jacobi polynomial
(not the integral approximation numerator denoted P_n elsewhere).
For the first identity expand (-3)^k=(125-128)^k, use
binom(n+δ,k)binom(k,j)=binom(n+δ,j)binom(n+δ-j,k-j),
then apply Vandermonde. The Jacobi expression is its standard
binomial expansion. B_n exchanges δ and -δ.

For δ=1/3, the classical Jacobi bound (NIST DLMF 18.14.1
and reflection in x) yields

    |125^n A_n(z)|, |125^n B_n(z)|
      ≤ 128^n binom(n+1/3,n) ≤ (n+1)128^n.

The final inequality follows from comparing each factor
(i+1/3)/i ≤ (i+1)/i. Also v_3(n!)≤n/2, so D_n≤3^(3n/2).

The new ingredient is the second prime interval. Write
θ(x)=Σ_{p≤x}log p. Rosser–Schoenfeld (1962), Theorems 9 and 10
provide θ(x)<1.01624 x for x>0, θ(x)>.980 x for x≥7481, and
θ(x)>.965 x for x≥2657. For n≥5583, both 1.5n≥7481 and
.6n≥2657. Therefore

    log G_n = θ(1.5n)-θ(n)+θ(.6n)-θ(.5n)
      > [1.5*.980 - 1.01624 + .6*.965 - .5*1.01624] n
      = .52464 n.

Since .52464 > (3/4)log 2, we obtain G_n > 2^(.75n).

Using 3^75<2^119 gives 3^(3n/2)<2^(2.38n). Also, for n≥5583,
5(n+1)≤2^(.01n). For example for n∈[5500,5599] this follows
from 5(n+1)≤28000<2^55, and each increase by 100 at most
doubles the left side and exactly doubles the right side.
Thus the integral pairs satisfy

    max(|P_n|,|Q_n|) ≤ 2^((216/25)n) = 2^(8.64 n).

These height estimates depend only on n, not on the prime p or q
of the hypothetical Erdős solution.

## 6. Strict contradiction (all descending multiples of 3)

Choose n=floor(c/14)+1; c>78156 implies n≥5583.
For both i=n and i=n+1 the congruence accuracy 14i+7≥c holds.
The determinant from section 2 ensures at least one of the
relevant integers L_i=P_i-XQ_i, or L_i=Y P_i+Q_i in the inverse
case, is nonzero. Its divisibility by 2^c gives

    2^c ≤ |L_i| ≤ (|X|+1) 2^((216/25)i).

Since i≤c/14+2, take base-2 logarithms and use section 1:

    c ≤ (8/21)c+2+(216/25)(c/14+2)
      = (524/525)c+482/25.

This is impossible for c>78156, since c/525>148.
(Using the looser integral exponential height with one extra binary
digit in Lean still gives a strict contradiction.)

Thus, **in the classical argument**, all descending multiples of 3
are excluded and the previous list {3,5,7,9} reduces to {5,7}.
The corresponding Lean theorem is conditional on the explicit
`General.PadeCertificate` hypothesis.

## 7. Lean audit, reproduction and remaining work

- Bridge37.lean: a weaker but independently checked criterion for u=9
  and the resulting conditional three-exponent reduction.
- Gcd37.lean: first-interval prime witnesses and common prime of
  both exact integral coefficients.
- Second37.lean: `residualWitness`, `secondCarry`, `secondCommon`,
  including factorial valuations and the two distinct progression factors.
- Product37.lean: `fullCommon` proves that the entire two-interval
  squarefree product divides both exact integral coefficients for n≥10.
- Height37.lean: the prime-log saving from explicit Chebyshev bound
  hypotheses, elementary denominator estimate, and size composition
  from the Jacobi bound; the coefficients 0.52464 and 8.64 are verified.
- General37.lean: theorem `Cubic850.N37.General.height3m`,
  the modular conversions, the final size contradiction, and
  `descending_two_from_pade`, all compiled in Lean 4.24.0.
  In particular `General.PadeCertificate` is a proposition in
  a theorem argument, not an axiom or a hidden `sorry`.
- The classical argument proving the certificate (generalized
  binomial integrality, formal power series, nonzero determinant, Jacobi
  theorem and explicit prime bounds) has not yet been assembled into a
  Lean theorem. The two common-factor intervals and height arithmetic
  are already verified given the exact coefficient equations and
  analytic inequalities respectively.
- Stage 37 uses standard Lean axioms plus inherited finite checks
  using native_decide (Lean.ofReduceBool, Lean.trustCompiler).
  No sorryAx in verified declarations.

Run `bash verify37.sh` with stages 27–36 and Mathlib v4.24.0
on LEAN_PATH. See verification-status.txt.

The exact Python diagnostics check all coefficients, divisibility,
consecutive determinants, heights and modular congruences for degrees
1–130 (check37.py), and the actual minimal degrees 5583 and 5584
(threshold37.py), with no floating-point estimate. These are checks,
not uniform proofs.

Next: prove the integrality, formal-series and determinant lemmas and
integrate the Jacobi and prime-distribution inputs into Lean.
In parallel, look for analogous rational anchors for odd exponents
5 and 7; the present cubic congruence cannot eliminate those.

### Classical references

1. NIST Digital Library of Mathematical Functions, §16.4(ii),
   Pfaff–Saalschütz balanced sum, Eq. 16.4.3:
   https://dlmf.nist.gov/16.4.E3
2. NIST DLMF, §18.5 (Jacobi binomial expansion) and §18.14(i),
   Eq. 18.14.1 (uniform Jacobi inequality):
   https://dlmf.nist.gov/18.5 and https://dlmf.nist.gov/18.14.E1
3. J. Barkley Rosser and Lowell Schoenfeld, *Approximate formulas
   for some functions of prime numbers*, Illinois J. Math. 6
   (1962), 64–94, Thms. 9–10, p. 71.
   https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf
