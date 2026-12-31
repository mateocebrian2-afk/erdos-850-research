# Stage 40 — Wronskians, evaluated content, and uniform prime-exponent cancellation

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).
Date: 2026-12-31. Builds on merged Stage 39 (PR #137).
This is a partial arithmetic advance, not an exclusion of u=5 or u=7,
and not a solution of Erdős #850.

## 1. Exact Padé Wronskian, every integer m≥2

Let A=A_n and B=B_n be the Stage 38 rational polynomials in U, both
of degree at most n, with F(T)=A(T^m)−T B(T^m). Define

    W(U) = m U (A'(U) B(U)−A(U) B'(U))−A(U) B(U).

The exact identity is

    W(U) = −a_n b_n (U−1)^(2n),

where a_n, b_n are the nth coefficients. This includes n=0.
For the proof use the chain rule:

    W(T^m)=T F'(T) B(T^m)
             −F(T)(B(T^m)+T (B(T^m))').

Since F has order ≥2n+1 at 1, W(T^m) is divisible by (T−1)^(2n).
Stage 38 compOrder transfers this order to U=1. The degree bound
deg W≤2n and its top coefficient −a_n b_n then give the formula.
The Euler derivative X d/dX leaves degree bounds unchanged; its
top-coefficient contribution cancels. Wronskian40 proves all of this.

For the actual normalized quintic integer polynomials H_s(T−S,S)
of Stage 39, S≠0, the corresponding integral identity is

    W(T) = −C_(+,n) C_(-,n) (T−S)^(2n).

HomWronskian40 proves the polynomial identity by rational scaling
and descent. If d divides all coefficients of both polynomials
and g divides both integer evaluations, then

    d*g | C_(+,n) C_(-,n) R^(2n),   R=T−S.

This follows because coefficient divisibility also divides the
derivative evaluations, and each summand of W has a g-factor
and a d-factor.

## 2. Upper bound on *evaluated* common factors (Lean)

For p≥7 prime, n≥1, p²>5n+1, p not dividing R, write
r=n mod p and rho=5^(-1) mod p, 1≤rho≤p−1.
Stage 39's exact valuation at k=n gives

    v_p(C_(+,n)) = [p−rho≤r],
    v_p(C_(-,n)) = [rho≤r].

If both indicators are 1, p is a common coefficient divisor and
the Wronskian divisibility with d=p bounds v_p(g) by 1. If at most
one is 1, take d=1. Therefore in ALL cases

    v_p(g) ≤ [rho≤r or p−rho≤r].

In particular the extra evaluated prime factors lie only in the
middle range min(rho,p−rho)≤r<max(rho,p−rho); when both indicators
are 1 the contribution to g is exactly the already-known p.
No claim is made that every eligible middle-range prime divides
the evaluated pair. Large40.largeEvalCap and capIntervals prove
these restrictions, with the following equivalent upper sieve:

| p mod 5 | necessary condition for p dividing the evaluated gcd |
|---|---|
| 1 | 5r≥p−1 |
| 2 | 5r≥2p+1 |
| 3 | 5r≥2p−1 |
| 4 | 5r≥p+1 |

The p not dividing R condition is essential.

## 3. Asymptotic ceiling outside the fixed anchor primes (classical)

For fixed R≠0 and S≠0, let g_n be the gcd of the evaluated
quintic pair and g_n^(R') its part supported on primes not dividing R.
For p≠5, each top coefficient satisfies

    v_p(C_(s,n)) = sum_(e≥1) (N_(s,e)−floor(n/p^e)),

where N_(s,e) counts the terms in {5i+s : 1≤i≤n}
divisible by p^e. Each difference is 0 or 1. Hence
v_p(C_(s,n))≤floor(log_p(5n+1)); at 5 the top coefficients
are units. The Wronskian bounds small primes by O(sqrt(n) log n)
in log gcd. For large primes use the upper sieve in Section 2.

As in Stage 39, separate j=floor(n/p), apply the prime number
theorem in the four progressions modulo 5 for fixed j, then use
the Chebyshev bound for p≤n/J to discard the j≥J tail.
The product of all eligible large primes has asymptotic bit rate

    B_5 = (1/(2 log 2)) sum_(j≥0)
           (1/(j+1/5)+1/(j+2/5)−2/(j+1))
        = 4.83013802780313731858... .

Consequently limsup log_2(g_n^(R'))/n ≤ B_5. This is an upper
bound, not an assertion that the evaluated gcd attains the ceiling.
The PNT-based asymptotic and numerical value are not formalized
in Lean, and no explicit finite-degree bound is claimed.
Standard PNT in AP reference: T. M. Apostol, Introduction to
Analytic Number Theory, Springer (1976), chapter 11.

For a=449, b=357 and z=−3, |R|=35645208657920=2^26*5*41*2591.
The quintic height estimate of Stage 39, after stripping 5^n,
would require a saving of

    log_2 |R| + log_2(5)/4 − 52*(43/55) = 4.94470996886...

bits per degree to cross 43/55. Even granting *all* eligible
primes outside R gives merely the optimistic score

    (log_2 |R| + log_2(5)/4 − B_5)/52
        = 0.784021488377... > 43/55 = 0.781818181818... .

This is a limitation of that particular height estimate and
source of saving. It is not a lower bound for the actual height,
not an obstruction for all anchors, and does not control the
remaining fixed odd primes 41,2591 dividing R. An even factor
cannot be counted as free savings in a power-of-two congruence.

## 4. A second Wronskian: Bessel polynomials

For r≥0 define the rescaled Bessel polynomial

    P_r(X) = sum_(j=0)^r r^(falling j) binom(r+j,j) X^j.

Its integral coefficients c_j satisfy

    (j+1)c_(j+1) = (r(r+1)−j(j+1)) c_j.

Thus A=P_r(X) and B=P_r(−X) satisfy
X²A''+(2X+1)A'=r(r+1)A and
X²B''+(2X−1)B'=r(r+1)B, respectively.
The derivative of

    J = X²(A'B−AB')+AB

is zero, degree J≤2r (the highest derivative term cancels),
and J(0)=1. In characteristic zero or characteristic >2r,
J=1. In particular these two polynomials cannot share a root.

In F_p, p prime, the descending factorial vanishes modulo p
for j≥p. For j<p the coefficient recurrence proves that the
whole polynomial depends only on r(r+1) mod p. Put t=r mod p
and h=min(t,p−1−t); then 2h<p and h(h+1)≡r(r+1) mod p.
Therefore P_r and P_r(−X), modulo ANY prime p, have no common
root. Bessel40 and PrimeBessel40 prove the identities and this
no-common-root theorem over F_p for every degree. No finite
enumeration in p or native_decide is used.

## 5. Exact denominator cancellation, every prime exponent (Lean)

Let m be any prime. Define the canonical normalized coefficients

    D_m(n) = m^(n+v_m(n!)),
    C_(s,k) = D_m(n) binom(n+s/m,k) binom(2n−k,n),  s=±1,

for 0≤k≤n. Their exact integer equation is

    m^k k! C_(s,k) =
        D_m(n) Π_(i<k)(mn+s−mi) binom(2n−k,n).

PrimeIntegral40 proves integrality for every prime m by the
coprime-step modular lifting lemma of Stage 39. The canonical
coefficients are nonzero. Put
H_s(R,S)=Σ_k C_(s,k)R^k S^(n-k).

- If m|R then m^n divides both evaluations.
- If m²|R then the entire D_m(n) divides both evaluations.
- If R=mL and m∤L, their common m-adic valuation is exactly n:
  both divisible by m^n, but not both by m^(n+1).
  No hypothesis on S, or on n mod m, is needed.

For the sharpness proof multiply H_s(mL,S) by n!, then use
the exact coefficient equation to obtain

    n! H_s(mL,S) = D_m(n) W_s,
    W_s = Σ_(j=0)^n factor(n,n−j,s) n^(falling j) L^(n−j) S^j,

where factor is the progression product times binom(n+j,n).
In F_m, since L is a unit, we have

    W_+ = L^n P_n(S/L),
    W_- = (−L)^n P_n(−S/L).

If both H_s were divisible by m^(n+1), both W_s would be zero
modulo m. Section 4 excludes this. PrimeStrip40 verifies the
exact integer identity, the reduction and exactPrimeStrip.
For odd m these cancellations preserve 2-adic accuracy since
all stripped factors are odd. Five40 separately verifies the
quintic statement directly using the five residues and no
native_decide; the generic proof additionally covers S divisible
by m.

This supplies the unconditional coefficient arithmetic for m=7
and every prime m. The existing actual quintic Padé bridge is
verified by Hom39. The enlarged generic coefficient formula has
not yet been connected to Stage 38's padeA/padeB definitions in
Lean for arbitrary m; that is an algebraic assembly task.

## 6. Reproduction and status

Nine modules compiled with Lean 4.24.0 and Mathlib v4.24.0.
All printed main theorems use only standard Lean axioms
propext, Classical.choice, Quot.sound or subsets. No sorry/admit
or custom axioms. See verification-status.txt and SHA256SUMS.
Set LEAN_PATH to Mathlib/package build paths, compile stages 38
and 39, and run bash verify40.sh. STAGE38_DIR and STAGE39_DIR
may override their default repository paths.

Next target: assemble the generic integral Padé correspondence
for m=7, and use the exact Wronskian/prime-content bounds to
assess septic anchors. For the quintic candidate, the fixed
anchor primes 41 and 2591 are the remaining possible source of
additional cancellation in the current size estimate, along
with genuinely improved approximation/height constructions.
The original simultaneous p-adic divisibility remains a
separate possible route. No global exclusion is claimed.
