# Stage 36 — prime-power and nested-residue bounds for descending u=9

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).

This snapshot builds on stages 27–35, in particular Stage 35 (PR #133).
It **does not claim to rule out u=9** or to solve Erdős #850.
The previous Stage 35 exclusion of descending u=15 implies the exact
reduction Cubic850.cuatro850: d < b and membership in the existing Family850
imply u ∈ [3,5,7,9].

## 1. General prime-power gain

PrimePower36.lean proves that if p is prime, p^v divides u,
D is nonzero and the earlier normalized determinant divisibility
gain u H e ∣ fac e * D holds, then

    Σ_i (v floor(f_i/H) + vp(floor(f_i/H)!))
        ≤ vp(Π_i f_i!) + vp(|D|).

It improves the earlier gain using p | u only. The lowerFourPower lemma
inserts the first four exact Legendre terms. This works for **arbitrary**
multiplicity v, not just v=2.

Floor36.lean, Binary36.lean and Arithmetic36.lean quantify the
consequence for the existing five-row profile of total size 5K,
where K=5n and n=floor(c/46). At K≥25000:

| Width | 3-adic contribution (K² log 2 units) | Combined binary + ternary |
| --- | ---: | ---: |
| H=2 | 3.28 | 25.08 |
| H=3 | 1.45 | 23.25 |

Prepared36.lean proves that any hypothetical Baja23 solution with u=9
actually produces these nonzero normalized minors, both widths, with no
extra size hypothesis on b,d. The bound c>234468 follows from
b≥1002 and c>26bu.

## 2. Arbitrary depth and nested residues

For an injective list A of M natural-number nodes with common residue
modulo p^v, singleResidueDepth proves a lower bound for twice the
Vandermonde valuation of v M(M−1) + 2 Σ_j vp(j!).
partitionValDepth extends this to arbitrary residue populations.

For two residue labels r,s (coarse modulo p and fine modulo p² within
each coarse class), write a_k for the coarse population and b_kj for
its fine populations. Nested36.lean proves:

    2 vp(Vand(A)) ≥ Σ_k [
      a_k(a_k−1) + Σ_j (b_kj(b_kj−1) + 2 Σ_(h<b_kj) vp(h!)) ].

In particular, this does not treat the two levels as independent or assume
uniformity. The fine populations are actual nested fibers.

Normal36.lean propagates this result through the multiblock binomial
determinant, retaining the additional p-adic valuation of the normalized
monomial in each mask. Columns36.lean instantiates these results for
u=9, with column labels l mod 3 and l mod 9. These are general assignment
lemmas, not floating-point estimates.

## 3. Certified finite sieve

Sieve36.lean excludes every candidate t<329 for a hypothetical
descending u=9 solution. From the existing arithmetic:

- 8 | t−9 and 3 ∤ t;
- p>10^8, d≥5, p^d | 3^(t−9)−1;
- p^d < 3^((t−9)/2).

The finite candidates starting at 185 are 185, 193, 209, 217, 233,
241, 257, 265, 281, 289, 305 and 313. For each, the factor products
are checked in Lean, pairwise gcds are below 10^8, and each factor is
either ≤10^40 or has a checked modular order certificate F with
Q<F^5. A prime divisor of such Q exceeds F, so its fifth power cannot
divide Q. No unproved primality of a large factor is used.

Statement36.lean combines the reduction and sieve:
u ∈ [3,5,7] or (u=9 and t≥329 and c>234468).
For finite-size estimates it also certifies 1/K≤T/329 and
0≤R−9.2<46T/329, with T=t/K and R=c/K.

## 4. Numerical exploration (not a proof)

The old profile has an estimated gap of about 1.22 K² log 2, using its
continuous binary and ternary gains. The two-level coupled assignment
optimization in couple36.py lowers the exploratory gap to approximately
0.4812 in the four-row/two-column profile (using a different normalization).
The asymmetric experiments try nearly degenerate
two-column geometries; none of the recorded profiles gives a certified
negative gap. These programs use floating-point optimization and
quadrature, with **no** exact inequality certificates. A one-column
profile cannot by itself prove a contradiction, as it loses the
dependence on q. Do not treat a nearly zero numerical gap as a proof.

The next goal is to transfer the nested valuation into the exact
finite-size moment/assignment framework, then obtain a strict certified
upper bound below the strengthened lower bound (possibly with clipping
or additional arithmetic information). This remains open.

## Reproduction and audit

Lean 4.24.0 and Mathlib v4.24.0 with the earlier compiled dependencies
on LEAN_PATH, including Final35 and Cierre11_28. Run bash verify36.sh
in this directory. The general p-adic, residue, and determinant lemmas
use standard Lean axioms only. The finite arithmetic and global inherited
results use native_decide (Lean.ofReduceBool, Lean.trustCompiler).
No sorryAx or custom axiom.

smallt36.py explores factor and order certificates, smallt36.json
contains the accepted exact inputs, and make_sieve36.py regenerates
the Lean finite checks from these inputs. The validity of the proof does
not depend on SymPy or any floating-point calculation.
