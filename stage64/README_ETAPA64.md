# Stage 64 — Higher p-adic separation and dual q-adic reconstruction

31 December 2026. **Partial research on the inverse branch of restricted
Family850, not a resolution of Erdős #850**. Inherited hypotheses include
the original equations, p>10^8 prime, b>=6, c<a, (u+2)b<d,
3<=u<t/2, t<2p, gcd(t,u)=1, and p not dividing t-u.
All inherited conditions relevant to each Lean theorem are explicit.

## 1. Stronger separation according to the first three digits of 2^(a2-a1)

Compare two actual candidates for the same p,b, with a1<a2. Write
P=p^b, U=2^a1, R=2^(a2-a1). The order h of 3 mod P divides
both T_i=t_i-u_i, so write T_i=h k_i. Define

    A=u1*k2, B=u2*k1,    0 < A,B < 2p^2.

The original shifted congruences at modulus P^3, raised to k2 and k1
respectively and with the common factor 3^(h*k1*k2) cancelled, imply

    (1+PU)^A = (1+PRU)^B mod P^3.             (1)

The first digit gives A=BR mod P. Suppose S divides P and R=1 mod S.
Then A=B mod S. In the doubled quadratic expansions of (1), the
quadratic coefficients A(A-1)U^2 and B(B-1)(RU)^2 agree mod S.
Reduce (1) to modulus P^2*S; cancel the constant term, P, the
quadratic terms and 2U (a unit). This proves

    A = BR mod P*S.                          (2)

If R is not 1 mod p^3, it is not 1 mod P. For S=p^m, m=0,1,2
and R=1 mod S, (2) forces the strict bound

    p^(b+m) < 2p^2 R.

Indeed otherwise A and BR are smaller than the modulus, hence equal;
then the stage-63 quadratic obstruction, applied with exponent B,
forces R=1 mod P, a contradiction. All its unit hypotheses follow
from u_i<p, p not dividing T_i and p odd. This recovers the old
spacing when m=0 and strengthens it by factors p and p^2 in
the other two cases.

If R=1 mod p^3, comparison modulo p^3 gives A=B because
A,B < 2p^2 < p^3. The reduced fractions u1/k1 and u2/k2 coincide,
so both u and t coincide. The equal-shift congruences can now be
compared at the full modulus p^min(d1,d2). Since p does not divide u,
LTE shows that their bases coincide modulo this same modulus.
Cancelling P and U yields

    R = 1 mod p^(min(d1,d2)-b),
    R > p^((u+1)b).

This is a separation linear in u in normalized logarithmic scale,
not merely a fixed number of p-adic digits. HigherSpacing64.lean,
RootRecovery64.lean and InversePair64.lean prove the generic cross
identities, full depth injectivity, and the original-equation
dichotomy.

## 2. Arbitrary-depth exact reconstruction of 2^a

Fix p,b,T=t-u,u. Put C=3^T and z=1+P*2^a. For every m with
b+m<=d,

    C z^u = 1 mod p^(b+m),    z=1 mod P.

For any principal unit z=1 mod p^b, its p^m-th power is 1 mod
p^(b+m). This is proved by induction from the first binomial digit.
Because 0<u<p, choose the positive modular inverse v of u modulo p^m,
so uv=1+p^m*k. Raising the actual congruence to v and using the
principal-unit exponent proves C^v z=1 mod p^(b+m).

Consequently, if W is extracted from the least positive representative
of C^(-v) modulo p^(b+m), dividing its difference from 1 by P, then

    2^a = W mod p^m.

When 2^a<p^m this becomes exact integer reconstruction. A representative
that is not a power of two then excludes the candidate. RootRecovery64
proves this directly from the actual equation, with the modular inverse
witness explicit. The Python routine computes the inverse exactly, with
no floating-point arithmetic.

Stage 62's logarithmic cap is
a log(2)/log(p)+b < 700e9+26.2e9 log(u). An elementary tangent comparison
shows that for u>=300e9 the right side is less than 6u. Since b>=6,
2^a<p^(ub), so reconstruction is exact at the guaranteed depth
m=(u+1)b. The same cap contradicts the high-branch separation for
two candidates with such a large common u. CapApplication64.lean
formalizes this comparison, taking the previously established cap as
an explicit premise. That guaranteed depth may be far too expensive
in practice; smaller m suffices once the known height fits.

## 3. A second, independent projector on the q side

Let J=aD-cB, B=b/g, D=d/g, g=gcd(b,d), as in stage 61.
The primitive conditions D odd, gcd(D,B)=gcd(D,c)=1 imply
gcd(D,2J)=1, because J+cB=aD. The Strip850.small condition
(bc+ad+c+d)^3<q implies both J^3<q and D^3<q.

From the original identity 2^J Y^B=X^D, B even and
Y+1=3^t q^u, X+1=3q, we obtain the q-adic condition

    2^J = (3q-1)^D mod q^2.

Square this relation. Let h be the order of 2 mod q and
ell=2J/h. Write 2^h=1+q A. Since
(3q-1)^2=1+q(9q-6), its first digit implies

    ell A + 6D = 0 mod q.

Here gcd(ell,D)=1, ell<=2J, and the cubic bounds ensure each
cross product ell_i*D_j is strictly smaller than q (since q>8).
As q is prime>=11, 6 is invertible. Therefore any two possibilities
for the same q have equal reduced fractions D/ell and identical
J,D. In particular **at most one normalized determinant pair is
possible for a fixed q**, without enumerating J and D.
DualQ64 proves the original q^2 congruence, primitive gcd argument
and this uniqueness theorem. The inherited normalized determinant
and cubic-strip hypotheses are explicit.

The projector is independent of the p-side recovery: computed q
can be checked against the unique normalized pair. Continued
fractions find the low-height fractions (or exhaustive scan for
tiny artificial q); the q^2 equality is then checked exactly.
For actual large q, finding its order by factoring q-1 can be costly.
This is a consistency and dimensional reduction, not a practical
complete search bound.

## 4. Verification

Lean 4.24.0, Mathlib v4.24.0, commit
f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The stage-63 sources
RecoverShift63.lean and Spacing63.lean are genuine archived dependencies,
recompiled locally. See BUILD_RESULT64.txt for the exact axiom reports.
No external theorem other than existing Mathlib (including LTE) is
needed for new modular results. The height cap is an explicit inherited
premise, originally obtained from Matveev.

Synthetic tests: 15,000 exact principal-unit root reconstructions;
26,341 constructed exact cross-congruences, 24,579 low-depth gap
checks, 2,801 high-depth checks. The q projector was independently
compared against all cubic-strip pairs for 2,258 primes <=20,000
(1 local hit). None is a claim of a genuine Family850 solution or a
search of its p>10^8 region.

No original global conclusion or uniform practical bound on u.
The next objective is a joint obstruction using the p-adic root
and q-adic determinant projectors, with attention to the actual
size and depth restrictions rather than simply expanding the old
residue sieve.
