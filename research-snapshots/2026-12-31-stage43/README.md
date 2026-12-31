# Stage 43 — A uniform descending exponent cap via weighted Matveev

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).
Date: 2026-12-31. Builds on merged Stage 42 (PR #140).

**Main result:** In the descending quintic/septic families, the two
original equations and the previously established descending conditions
imply

    b < 10^12, d < 10^12, log c < 2^138 log 2,
    equivalently c < 2^(2^138).

The former uniform bound was c < 2^(2^28000), and the previous upper
bound on d alone was 2^9015. The new b cap does not require the
superelliptic theorem, a prior upper bound on p or c, or a numerical
lattice with a fixed value of p. It follows from the original weighted
form of Matveev's theorem (rather than the familiar unweighted
coefficient-height corollary). The bound on c combines that new result
with the Stage 42 height estimate. These are unconditional classical
consequences of the cited published theorems under the displayed
descending hypotheses; in Lean those two literature inputs are explicit
propositions, not newly introduced axioms.

The bounds are still too large to close u=5,7 by the existing sieve.
**No complete exclusion of either branch or solution of Erdős #850
is claimed.**

## 1. Exact positive form from both equations

Let p be prime, p>=101, a>=2, b>=1, 3<=d<b, c>0, u in {5,7},
u<t<2p, 3^t<q, and suppose

    2^a p^b + 1 = 3q,
    2^c p^d + 1 = 3^t q^u.

These hypotheses are weaker than the recorded size and arithmetic
conditions of the descending family Baja23 (Stage 23). Define

    A = 2^a p^b, T=t-u, E=c-au, M=bu-d.

Exactly

    2^c p^d = 3^T(A+1)^u-1.

Because T>=1, A>=1 and u>=5,

    3^T A^u < 2^c p^d < 3^T(A+1)^u.

The lower inequality follows from the positive integer gap
(A+1)^u-A^u>=1 and 3^T>=3. Hence E>0, M>0, and the real linear form

    L=E log 2 - T log 3 - M log p

satisfies

    0 < L < u log(1+1/A) <= u/A <= 7/A.

All these estimates, including subtraction of natural exponents and
positivity, are verified in Weighted43.lean (positiveForm).

## 2. Bound the binary exponent by the variable prime

Modulo 2^a, the exact identity gives 3^T=1 (mod 2^a), since c>a.
The parity lemma oddT from Stage 42 forces t odd, hence T even.
The standard 2-adic LTE formula is

    v_2(3^T-1)=2+v_2(T).

Therefore 2^a <= 4T < 8p <= p^2.

This is kernel-checked in dyadicSize using Mathlib's LTE theorem
padicValNat.pow_two_sub_pow. In particular

    a log 2 <= 2 log p,  log A <= (b+2)log p.

Since 3^t<q<=A, T log 3 <= (b+2)log p.

## 3. Weighted coefficient parameter eliminates the unknown height

Use E. M. Matveev, *An explicit lower bound for a homogeneous rational
linear form in logarithms of algebraic numbers. II*, Izvestiya:
Mathematics 64:6 (2000), 1217–1269, Theorem 2.1, formulas (1.3),
(2.1)–(2.3).
[Authoritative PDF](https://www.mathnet.ru/eng/im314);
[English article DOI](https://doi.org/10.1070/IM2000v064n06ABEH000314).

Specialize to the real rational field, n=3, D=1, kappa=1,
alpha=(2,3,p), b_j=(E,-T,-M). The logarithms are linearly
independent over Z by unique prime factorization and M>0.
Take heights A_1=log 2, A_2=log 3, A_3=log p.
The weighted coefficient parameter is

    B0=max(1, E log 2/log p, T log 3/log p, M).

This is the key difference from the familiar unweighted maximum.
Since 0<L<=7/A<=1<log p and M<=7b,

    E log 2 = L+T log 3+M log p <= (8b+3) log p,
    B0 <= 12b.

Use B=12b, a valid upper bound on B0. Matveev's exact coefficient is

    C = (16/6) exp(1)^3 * 9 * 5 * 16^4 * ((3/2) exp(1));
    C0 = 101/5 + (11/2) log 3;
    K = C C0 log 2 log 3;
    log L > - K log p log((3/2) exp(1) B).

Constants43.lean proves K<=20,000,000,000, using exp(1)<=11/4,
log 2<=7/10, log 3<=7/5 (log 3<=2 log 2), C<=700000000,
C0<=28. All comparisons are checked in Lean. Also
(3/2)exp(1)<5, so the exact weighted theorem implies

    log L > -20000000000 log p log(60b).

On the other hand, L<=7/A and p>=101 imply

    log L <= log 7 - a log 2 - b log p <= (1-b)log p.

Cancel the positive log p:

    b < 1+20000000000 log(60b).

This inequality yields b<10^12 without considering any p.

Indeed take N=10^12 and suppose b>=N. Since 60N<2^46 and log 2<=1,
log(60N)<=46. The elementary tangent inequality log(b/N)<=b/N-1
gives

    b < 1+20000000000(46+b/N-1)
      = 900000000001 + b/50,

contradicting b>=N. InvertBound and boundB prove the entire inference.
No LLL or unverified floating-point computation is involved.

## 4. Consequence for the upper bound on c

Since d<b<10^12<2^40, Stage 42 gives

    c <= 64 * 2^(100000 d^3).

Thus log c< (6+2^137) log 2 < 2^138 log 2, which is the claimed
uniform effective upper bound. The more direct decimal-exponent form
c < 2^(10^41+6) also follows, but the main Lean statement uses
the binary bound and avoids huge explicit numbers.

The result reduces the double-logarithmic cap from 28000 to 138.
It also makes the search in the projective exponent variables b,d
finite independently of p. It does NOT make the direct enumeration
of all c, or all b,d pairs, practically feasible.

## 5. Formal verification

Lean 4.24.0, mathlib 4.24.0. Compile the files in the order:

    Weighted43.lean
    Cap43.lean
    Constants43.lean

They import the earlier Stage 42 modules and Mathlib's LTE and
exponential-bounds modules. The latter is a standard Mathlib
dependency and was compiled locally where it was not cached.

- Weighted43: exact reduction, positivity and upper estimate of L,
  binary exponent bound via LTE, and scalar inversion.
- Cap43: weighted parameter <=12b, absolute b bound, and the improved
  c cap from the Stage 42 estimate.
- Constants43: rounding of the exact parameter in Matveev's theorem
  proved in Lean; final theorem effectiveFromExact.

MatveevExact explicitly states the specialization of the cited
published theorem (including the monotone upper-bound version of B).
SuperellipticInputs is the Stage 42 specialization of the published
superelliptic estimates. Their deep proofs are not formalized here.
No new axioms or sorry. All reported theorem axiom lists contain only
propext, Classical.choice, Quot.sound. See verification.log.

## 6. Next goal

Exploit the new absolute b,d bound in the projected exponent sieve
of Stages 23–26, with the remaining conditions d odd and u not dividing d.
A direct 3-logarithm lattice with an unknown p would not be a valid
uniform reduction; avoid substituting an arbitrary numerical prime.
The next objective is a uniform modular/reticular reduction of the
bounded exponent region, rather than brute force over c.
