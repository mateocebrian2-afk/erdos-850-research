# Stage 39 — Exact quintic coefficient content and denominator cancellation

Continues Stage 38, targeting the descending u=5 family of Erdős #850.
This is a partial result, not a solution of that family or of #850.

## 1. Canonical integer quintic coefficients

For n≥0, 0≤k≤n and s=±1 define

    D_5(n) = 5^(n+v_5(n!)),
    C_(s,k) = D_5(n) binom(n+s/5,k) binom(2n-k,n).

The coefficients in the shifted variable Z=U−1 are nonnegative
integers (indeed positive for k≤n). Equivalently

    5^k k! C_(s,k) =
        D_5(n) product_{0≤i<k}(5n+s−5i) binom(2n−k,n).

For any prime p≠5, put e=v_p(k!). Lift a top integer t≥k with
5t≡5n+s modulo p^e. The progression product is congruent to
5^k t(t−1)...(t−k+1), divisible by p^e. At p=5 the denominator
5^k k! has valuation k+v_5(k!)≤n+v_5(n!). Hence the integer
division defining C is exact. Integral39 proves the more general
coprime-step modular lifting lemma progressionDivisible and the
quintic integralDen, coeffEquation.

Vand39 proves the generalized Vandermonde change of variable.
Link39 identifies the unshifted rational polynomials with the
actual Stage 38 padeA 5 n and padeB 5 n. Normalize39 and Hom39
give the integer polynomial correspondence.

## 2. Exact large-prime criterion

Let n≥1, p≥7 prime, p²>5n+1; r=n mod p, l=k mod p and
rho=5^(-1) mod p, 1≤rho≤p−1. Set t_+=(r+rho) mod p and
t_-=(r+p−rho) mod p. Then the exact valuation is

    v_p(C_(s,k)) = [p≤r+((r−l) mod p)] + [t_s<l].

The first term comes from the binomial coefficient (Legendre/Kummer);
the second from the exact progression valuation minus that of k!.
The p² assumption ensures only first-order valuations occur in the
products and factorials. Both terms are indicators.

Consequently p divides every coefficient of both polynomials iff

    r≥max(rho,p−rho).

Necessity already follows from k=n, where the carry is zero;
sufficiency follows by separating the cases l≤r and l>r.
At k=n the valuation is at most one, so any such prime contributes
*exactly* one to the common coefficient gcd. There is no restriction
on floor(n/p).

| p mod 5 | rho | equivalent condition |
|---|---|---|
| 1 | (4p+1)/5 | 5r≥4p+1 |
| 2 | (2p+1)/5 | 5r≥3p−1 |
| 3 | (3p+1)/5 | 5r≥3p+1 |
| 4 | (p+1)/5  | 5r≥4p−1 |

Val39, Residue39 and Exact39 establish the local valuation,
equivalence and upper bound one in Lean, and Integral39 specializes
to the canonical (unconditionally integral) coefficients.

Define G5(n) as the product of primes satisfying the criterion,
p≥7, p²>5n+1 and p≤2n. Common39 proves G5 divides both polynomial
evaluations at every integer anchor.

## 3. Exact asymptotic coefficient-content rate (classical)

Let G_n = gcd of all C_(s,k) for both signs. The p=5 valuation of
G_n is zero by k=n (the progression factors are 5-units).
For every other prime, k=0 gives v_p(G_n)≤v_p(binom(2n,n)).
Kummer bounds each such valuation by log_p(2n); hence primes
p≤sqrt(5n+1), and the fixed primes 2,3, contribute
O(sqrt(n) log(n)) to log G_n.

For the other primes, Section 2 is exact. Write j=floor(n/p).
Each class modulo 5 selects an interval of the form

    n/(j+1) < p ≤ (5n ± 1)/(5j+h),

where h=3 for classes 2,3, and h=4 for classes 1,4, with the
sign given by the exact inequality above. For finitely many j,
the prime number theorem in arithmetic progressions gives a
weighted logarithmic count with density 1/4 per class.
The tail j≥J lies in p≤n/J and contributes O(n/J) by the
ordinary Chebyshev bound. Thus, taking n→∞ then J→∞,

    lim log(G_n)/n = lim log(G5(n))/n
      = (1/2) sum_(j≥0) (1/(j+3/5) + 1/(j+4/5) − 2/(j+1))
      = 0.675598225398131576... (natural logs).
    lim log_2(G_n)/n = 0.974682209415268551... .

In particular, improving the treatment of small primes cannot
improve this *asymptotic* coefficient-content rate. This argument
uses the classical PNT in arithmetic progressions and is **not**
formalized here; it does not supply an explicit finite-n bound.
Standard reference: T. M. Apostol, Introduction to Analytic
Number Theory, Springer (1976), chapter 11.

## 4. Anchor-dependent power of 5

Define H_s(R,S)=sum_(k=0)^n C_(s,k) R^k S^(n-k).
Since v_5(C_(s,k))≥n+v_5(n!)−k−v_5(k!), each summand is
divisible by 5^n if 5|R. If 25|R, each is divisible by D_5(n),
since 4 v_5(k!)≤k. Both estimates hold for arbitrary integer S,R,
all n (including zero). They combine multiplicatively with G5(n),
which contains no factor 5. The combined divisibility statements
are verified by Common39.combinedStrip5 and combinedStrip25.
An odd common factor can be divided out without changing the
power-of-two congruence (Den39.cancelOddScale for powers of 5).

Hom39.quinticConcrete establishes the completely concrete
congruence for integers a,x,T with a,x odd, v≤c≤v(2n+1):

    a^5 ≡ T (mod 2^v), x^5 ≡ T (mod 2^c)
    => 2^c | a H_+(T−a^5,a^5) − x H_-(T−a^5,a^5).

No assumed existence of integral coefficients and no assumed
normalization are needed. This theorem links directly to the
verified normalizedAnchor from Stage 38.

## 5. Size implications and remaining gap

In the candidate a=449, b=357, target z=−3, T=z b^5,
the absolute difference is 35645208657920 = 2^26*5*41*2591.
Using the opposite-sign anchor size estimate from the Padé
coefficient bound, the new asymptotic height/accuracy score is

    (log_2 |T−a^5| + (log_2 5)/4 − 0.9746822094...)/(2*26)
    = 0.8581648695... .

The residual denominator cost is (log_2 5)/4 rather than
(5/4)log_2 5; it is zero when 25|R. Required u=5 score is
strictly below 43/55=0.781818..., so the present bound is not
sufficient. The score is asymptotic, not a uniform finite-degree
inequality, not a lower bound for all possible methods or anchors.

measure39.py computes exact integer coefficients and the *entire*
evaluated-pair gcd at degrees 50,100,200,500,1000,2000. It reports
the height after dividing only the odd gcd (dividing an even gcd
would lose accuracy). The last sample score for the 449/357
anchor is 0.858096. Its extraOdd/n diagnostic subtracts log2 of
the full coefficient gcd, so can be slightly negative when that
gcd contains powers of 2. This does not imply a negative valuation.
anchors39.py is a finite exploratory Gauss/Hensel search up to
2^768, requiring mpmath; its scores are heuristic, not exhaustive
certificates. No explored candidate crosses its target.

## 6. Verified artifacts

Lean v4.24.0, Mathlib v4.24.0. All ten modules compiled; the
printed axioms of the checked major declarations are only
propext, Classical.choice and Quot.sound (or subsets).
No sorry/admit or custom axioms. Asymptotic analysis, the numerical
scores and the search are not Lean theorems.

To reproduce, build the dependency Stage 38 using verify38.sh
and the same Lean/Mathlib version, set LEAN_PATH to the Mathlib
and package build paths, then run bash verify39.sh. The script
adds the current directory and Stage 38 repository snapshot path, or STAGE38_DIR
if specified. See verification-status.txt and SHA256SUMS.

- Val39, Residue39, Exact39: exact local content.
- Den39, Integral39, Common39: unconditional integrality,
  denominator removal and product divisibility.
- Vand39, Link39, Normalize39, Hom39: exact connection to the
  Padé pair and concrete modular congruence.

## 7. Decisive next target

The coefficient gcd has reached its asymptotic limit for this
normalization. A genuinely different source of exponential
saving is needed. Investigate the common factors appearing
only after evaluating at a rational anchor, and the original
equation's simultaneous p-adic divisibility. For example, the
polynomial Wronskian identity suggested by the order 2n+1,

    5 U(A'B−AB')−AB = −a_n b_n (U−1)^(2n),

where A,B are the degree-n rational polynomials in U, can
constrain the evaluated gcd. This is a proposed direction,
not an additional Lean result here. No exclusion of u=5,7 or
resolution of Erdős #850 is claimed.
