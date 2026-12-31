# Stage 62 — Inverse orientation: logarithmic cap and fixed-u finite boxes

31 December 2026. **Partial research on the restricted Family850**, not a
solution of Erdős #850 and not an exhaustive computation. The inverse
orientation has c < a, (u+2)b < d, u ≥ 3, 2u < t < 2p, p > 10^8,
and equations

    X+1 = 3q,   Y+1 = 3^t q^u,   X = 2^a p^b,   Y = 2^c p^d.

The stage 23 structural estimates and arithmetic hypotheses of Family850
are inherited; no conclusion for arbitrary triples of integers is claimed.

## 1. Orientation-free use of the ternary determinant

The proof of Baja23.salto in the archived Salto23.lean does not use d < b.
Review of the exact source shows that the determinant conclusion close21
applies to the right equation alone, with d odd, gcd(c,d)=1, 3 not dividing d,
p ≥ 40000, q ≥ 11, u ≥ 3. These primitive conditions come from
algebraic_reduction and positive_core for Family850, independently of
orientation.

    3^t < p^1000   OR   3^(33t) < q^u.

Indeed, if both strict alternatives fail, w = t log(3)/log(p) ≥ 1000,
t ≥ 9w; the right equation gives

    t log(3) < c log(2) + d log(p) ≤ 34t log(3).

Use the original signed congruence, pequenoAbierto21 and close21 with
parameter 34. This is a transfer of an existing determinant, not a new
determinant estimate.

TernaryCore62.lean is the exact original Ternaria21.lean with only the unused
import Rutas21 and the final unrelated theorem ternaria850 omitted; the bodies
of energy21, close21 and signed21 are unchanged. Two axiom queries were
appended. Original file SHA-256:
805f73a9d802862c31efce4c5ada3be063983b6aa1928991d8017901114bf0e5.
Slim file SHA-256:
33a286cbce91afd05769ffaf51574e96fcd48c10bf32b8168dbbd817dec5a0a3.
The original dependencies are taken from the archived stage 29 ZIP,
not reconstructed as assumptions or placeholder objects.

The half-shift estimate in algebraic_reduction gives
p^b < 3^((t-u)/2) (integer division in the source), hence p^(2b) ≤ 3^(t-u).

## 2. New cap without a bound on p

Write T=t-u, e=au-c, M=d-bu>0 and ell=b+a log(2)/log(p).
Since Y+1=3^T(X+1)^u,

    0 < L = log(Y) - log(3^T X^u)
          = M log(p) - e log(2) - T log(3) < u/X.

Both e log(2) and T log(3) are nonnegative and less than M log(p).
Thus the weighted parameter in Matveev's theorem can be chosen as **M**,
with positive coefficient on log(p). The three prime logarithms are
linearly independent over the integers by unique factorization. The same
numerical constant as stage 56 gives

    -13.1e9 log(p) log(5M) < log(L) < (1-ell) log(p)

using u<p. Therefore ell < 1+13.1e9 log(5M).

The second equation and q≤X give d log(p)<t log(3)+u log(q).
In the small ternary branch, d<1000+u ell. In the other branch,
d<(34/33)u ell. Both imply M≤d<2u(ell+1000), and hence

    ell < 1+13.1e9 log(10u(ell+1000)).

An explicit tangent inequality for the logarithm solves this implicit
inequality:

    ell < C(u) = 700000000000+26200000000 log(u)
    d < 2u(C(u)+1000).

For 3≤u≤15, a separate sharper tangent gives ell<420000000000.

There is also a much stronger b-dependent split. In the first branch
p^(2b)≤3^T≤3^t<p^1000, so **b<500**. In the second,
66b log(p)≤33T log(3)<u log(q)≤u ell log(p). Thus

    b < 500   OR   66b < u ell.

In particular, for u=3,5,7,9,11,13,15, the common cap on ell gives
66b<420000000000u (the same inequality also follows in the small branch).
These are not practically small boxes; the extra linear restriction can
be used to prioritize later work on normalized B=b/gcd(b,d).

## 3. Classical effective finite box for every fixed u

This does not replace the repository's existing full-problem effective
finiteness note based on abc. It is an alternative, classical and
parameter-sensitive bound for the inverse family, independent of abc.

Set D=2u(700000001000+26200000000u); because log(u)≤u-1,
the previous bound implies d≤D. Write c=dk+r, t=uj+s, with
0≤r<d, 0≤s<u. The right equation becomes

    2^r P^d + 1 = 3^s Q^u,   P=2^k p,   Q=3^j q.

This is a superelliptic equation over the integers with fixed
coefficients and exponents once u,d,r,s are fixed.
The polynomial f(Z)=2^r Z^d+1 has no repeated root: its derivative
has only root 0 and f(0)=1. Its degree is d≥2, and u≥3.

Apply Theorem 2.1 of Bérczes, Evertse and Győry (2013) with K=Q (the
rational number field), S={infinity}, m=u, n=d, and coefficient height
h_hat=log max(1,2^r,3^s). Here the number of places is 1, the absolute
field discriminant and Q_S both equal 1. For positive integer solutions,
h(P)=log(P), h(Q)=log(Q). Since h_hat≤(D+u)log(3), and d≤D,

    max(log(P),log(Q)) ≤ H =
          (6D)^(14u^3 D^3) * 3^(8u^2 D^3 (D+u)).

As log(3)>1, p,q≤3^(H+1). Also a≤2^a≤3q, c<a, b<d, t<2p.
Consequently all seven unknowns p,q,a,b,c,d,t are strictly below

    N(u) = 3 * 3^(H+1) + D + 1.

This is an enormous effective finite box per fixed u, **not a
numerically practical search, nor a bound on u itself**. It narrows the
remaining fundamental analytic challenge to obtaining a usable uniform
bound on u, or exploiting the simultaneous p/q congruences to obtain
much stronger restrictions. The merely finite box does not establish
nonexistence in any inverse branch.

## 4. Lean scope and sources

- Lean 4.24.0, Mathlib v4.24.0.
- PrimeMatveev62.lean: archived numerical constant and prime-log
  independence, inverse signs and weighted specialization.
- InverseCap62.lean: exact binomial gap, both logarithmic tangent
  inequalities, inverse height and b split.
- Superelliptic62.lean: exact integer normalization and finite box.
- TransferSalto62.lean: ternary dichotomy transfer and Family850
  wrappers, using the original structural estimates p>10^8,
  t<2p, c<a, (u+2)b<d as explicit premises.
- Matveev and the superelliptic bound are named external **propositions**,
  not Lean axioms or proved here. The proof of the specialization of
  Theorem 2.1 to the conservative integer bound is above; not a
  machine verification of that published theorem.
- verify62.sh: standalone Lean verification; optionally provide the
  unpacked Residuo15_850 source directory to reproduce the original
  determinant dependency closure and structural transfer.

References:
1. E. M. Matveev, *An explicit lower bound for a homogeneous rational linear
   form in the logarithms of algebraic numbers. II*, Izvestiya Math. 64
   (2000), 1217–1269, Theorem 2.1,
   https://doi.org/10.1070/IM2000v064n06ABEH000314.
2. A. Bérczes, J.-H. Evertse, K. Győry, *Effective results for hyper- and
   superelliptic equations over number fields*, Publ. Math. Debrecen 82
   (2013), 727–756, Theorem 2.1, equation (2.4),
   https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4,
   https://arxiv.org/abs/1301.7168.
3. Repository archive: research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip
   (Finitud850.lean, Ternaria21.lean, Parametros21.lean,
   Salto23.lean, Estructura850.lean).
