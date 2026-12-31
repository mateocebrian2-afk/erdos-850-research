# Stage 38 — Exact sparse Padé interpolation for all integral exponents

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).
Date: 2026-12-31. Builds on Stage 37 (PR #135).

**Status:** New unconditional, kernel-checked algebraic construction of the
Padé order and the nonzero consecutive determinant, for every integer m≥2.
The modular accuracy for odd m is now proved given integral coefficient
normalization, not assumed as a Padé hypothesis. In the cubic case this
replaces the hypergeometric and formal-series parts of Stage 37.
The coefficient integrality and quantitative size/prime-distribution
inputs still require assembly in Lean. In particular this is NOT a
complete Lean proof of Stage 37's CubeCertificate, NOT an exclusion
of descending u=5 or 7, and NOT a solution of Erdős #850.

## 1. Sparse nodes and exact moments (uniform in m)

For m≥2 and n≥0, let S={mj,mj+1 : 0≤j≤n}, with 2n+2 distinct nodes,
and w_e=1/Π_{f∈S,f≠e}(e−f). Lagrange interpolation gives for every
polynomial H of degree <2n+2:

    Σ_{e∈S} w_e H(e) = [T^(2n+1)] H(T).

Use H(T)=T(T−1)···(T−k+1)/k!. The sum with H(e)=binom(e,k)
vanishes for k<2n+1, and equals 1/(2n+1)! for k=2n+1.
Consequently Σ_e w_e T^e has a zero at T=1 of EXACT order 2n+1.
This includes n=0. No analytic series, hypergeometric identity,
nonvanishing conjecture or spectral estimate is involved.

## 2. Identification of the explicit coefficients

Write δ=1/m and

    a_j=binom(n+δ,j) binom(n−δ,n−j),
    b_j=binom(n−δ,j) binom(n+δ,n−j),
    A_n(U)=Σ_j a_j U^j, B_n(U)=Σ_j b_j U^j.

Define R=Π_{l=1}^n (ml−1)(ml+1), which is positive. Separating the
same-row and cross-row factors in the barycentric denominator gives

    1/w_(mj)   = −m^n j! (n−j)! Π_{l=1}^j(ml−1) Π_{l=1}^{n−j}(ml+1),
    1/w_(mj+1) = +m^n j! (n−j)! Π_{l=1}^j(ml+1) Π_{l=1}^{n−j}(ml−1).

Direct product cancellation yields a_j=−R w_(mj) and b_j=R w_(mj+1).
Thus A_n(T^m)−T B_n(T^m) is −R times the sparse polynomial.
It has exact order 2n+1 at 1 for every m≥2.

These are precisely the Stage 37 Padé polynomials after U=1−Z:
expand (1−Z)^j and use the finite generalized Vandermonde identity

    Σ_{j=k}^n binom(n+δ,j) binom(n−δ,n−j) binom(j,k)
      = binom(n+δ,k) binom(2n−k,n).

This last change-of-variable equivalence to the Stage 37 convention
is classical; it is not separately formalized here. Lean defines
a_j,b_j by the equivalent explicit falling-factorial products.

## 3. Consecutive determinant, with no restriction on the exponent

Let F_n(T)=A_n(T^m)−T B_n(T^m) and

    D_n(U)=A_n(U) B_(n+1)(U)−A_(n+1)(U) B_n(U).

Then

    D_n(T^m)=F_n(T) B_(n+1)(T^m)−F_(n+1)(T) B_n(T^m).

The first product has exact order 2n+1 at T=1: B_(n+1)(1)>0
because every explicit coefficient is positive. The second product
has order at least 2n+3. Hence D_n is nonzero and the composite
has order 2n+1. Substitution U=T^m preserves multiplicity at 1
because T^m−1=(T−1)(1+T+···+T^(m−1)), with the second factor
equal to m at 1. The degree bound deg D_n≤2n+1 now forces

    D_n(U)=κ_n (U−1)^(2n+1), κ_n≠0.

For any U≠1, the determinant of the evaluations is nonzero.
All these statements (including the normalized integer-pair determinant)
are verified in Det38.lean and Pair38.lean.

## 4. Homogenization and modular accuracy (no power series)

Let a be a nonzero integer anchor and let A,B∈Z[U] be normalized
polynomials satisfying, in Q[U],

    A(U)=s A_n(U/a^m), B(U)=s B_n(U/a^m),

for any rational s. Define H(X)=a A(X^m)−X B(X^m).
Then H(X)=a s F_n(X/a), and therefore (X−a)^(2n+1) divides
H(X) in Q[X]. Because the divisor is monic and integral, the
divisibility descends to Z[X]. In particular, if m is odd,
a and x are odd, a^m≡D (mod 2^v), x^m≡D (mod 2^c), v≤c,
and c≤v(2n+1), then the odd-exponent LTE identity

    v_2(x^m−a^m)=v_2(x−a)

gives x≡a (mod 2^v), and evaluating H gives

    2^c | a A(D)−x B(D).

The proof in Lean uses emultiplicity, hence also covers x=a.
This is normalizedAnchor in General38.lean; normalization is an
explicit equality, not a hypothesis of Padé approximation.
For a rational anchor a/b (odd a,b), replace x with bx and
D with b^m D; the same theorem applies.

Cubic specialization a=5, m=3, D=−3, v=7:

    2^c | 5 A(−3)−x B(−3)  when x³≡−3 mod 2^c,
    2^c | 5y A(−3)+B(−3)   when 3y³≡1 mod 2^c,

for 7≤c≤14n+7. For the latter, set x=−3y²; then x³≡−3 and
xy≡−1 modulo 2^c. These versions are checked in Bridge38.lean
and Scale38.lean. Bridge38's direct cubic lemma uses a finite
native_decide check on ZMod 128; the uniform normalizedAnchor
and oddPowerCancel theorems use only standard Lean axioms.

The Stage 37 integral coefficient scaling, its two-interval common
factor G_n, and archimedean bounds are separate tasks. The abstract
normalization equalities are not a proof of their existence with the
required size. They allow us to replace the entire formal-series step.

## 5. Quantitative obstruction in the quintic/septic families

From the earlier descending reductions (Stage 37 §1), put
L=log q, T=t log 3, C=c log 2, t=uh+r, Y=3^h q.
Then T<L, uL+(T+u log 3)/2≤C, and log Y≤L+T/u.
Thus

    u=5: log Y ≤ (12/55) C,
    u=7: log Y ≤ (16/105) C.

Height38.lean checks the linear inequalities and the margin for
the exponent 5/2. For these cases the required size exponents
to the Padé pair are strictly below 1−12/55=43/55 and
1−16/105=89/105 respectively.

Exploratory search lattice38.py uses Hensel roots and Gauss
reduction for signs ±3^r, r=1..(u−1)/2, moduli up to 2^512;
the score is a heuristic based on the real-side bound and an
optimistic common denominator saving. No explored anchor passes
the target. For example, for u=5,r=1, a=449,b=357:

    449^5 + 3*357^5 = 35645208657920,
    v_2 = 26.

The estimated score is ~0.912 versus 43/55≈0.782. This is a
finite exploratory search, not a lower bound for all anchors and
not a proof of impossibility of the method.

## 6. Qualitative finiteness, not effective exclusion (classical)

For either fixed u=5 or u=7, the prior reductions imply
gcd(t,u)=1; hence r∈{1,...,u−1}. The modular equation gives
3^r Y^u≡1 mod 2^c. There is a unique odd 2-adic root α of
3^r α^u=1 by Hensel's lemma (the derivative is odd). Since
r is not divisible by u, α is algebraic irrational (use the
3-adic valuation of a hypothetical rational root).
For Y odd, factoring the difference shows
|Y−α|_2=|3^rY^u−1|_2≤2^(−c). The root difference factor
is a 2-adic unit since it is a sum of u odd products.

With the preceding height bound, 2^(−c)<Y^(−5/2)
as c>0. Ridout's p-adic Roth theorem implies only finitely
many positive integral Y satisfy this inequality for each
fixed α. Since 3^rY^u−1 is a fixed nonzero integer for fixed Y,
c is bounded for that Y by its 2-adic valuation.

This gives qualitative finiteness of possible (Y,c) in the
remaining descending families, conditional on the earlier
reductions. It is not effective, does not exclude any finite
number of candidates, and Ridout's theorem itself is not
formalized in Lean here. It cannot replace the needed effective
Padé height bound.

Reference: D. Ridout, "The p-adic generalization of the
Thue-Siegel-Roth theorem", Mathematika 5 (1958), 40–48,
https://doi.org/10.1112/S0025579300001339.

## 7. Verification and decisive next target

All included Lean modules were checked with Lean 4.24.0 and
Mathlib v4.24.0, using the supplied verify38.sh. See verification-status.txt
and SHA256SUMS. No sorry/admit or new axioms. The files are standalone
with respect to earlier stages; Mathlib is required.

- Moment38: weighted moments, exact first nonzero coefficient.
- Nodes38: two rows, cardinality, exact order of sparse Padé.
- Products38: explicit barycentric factors.
- Coeff38: explicit Padé coefficients and exact order for m≥2.
- Bridge38: Q to Z monic descent, cubic modular accuracy/inverse.
- Scale38: normalized cubic order, direct and inverse congruences.
- Odd38: elementary odd-power cancellation using LTE, arbitrary anchor.
- General38: normalizedAnchorOrder and normalizedAnchor for odd m.
- Det38: uniform determinant formula and nonvanishing.
- Pair38: nonzero determinant for normalized integer pairs.
- Height38: real linear bounds and Roth margins for u=5,7.

Next objective: an EFFECTIVE coefficient-height/divisibility estimate
with exponent <43/55 for u=5, and <89/105 for u=7, or a stronger
arithmetic constraint coupling 3^t,q and the original p^d.
The generic polynomial order and consecutive determinant are no longer
obstacles. Do not claim the problem is solved.
