# Proof dependency and audit register

## What the starting hypothesis means

The proof concerns the original source structure `Cubic850.Baja23 p q a b c d t u` plus u=5 or 7, not arbitrary triples with equal prime supports. It assumes primes p,q, r=1, 2^a p^b+1=3q, 2^c p^d+1=3^t q^u, 6|b, b>0, 5≤d<b, 3≤a,c, and the original size/parity conditions. The source `Estructura850.lean` reduces the specified `Family850` to orientation cases. The entire prime-support problem is larger than this family.

The archived original Lean files and their `#print axioms` logs were inspected (not freshly rebuilt in this environment, which lacks Mathlib). The target reports show no sorryAx:

- Datos23.lean, Baja23.basic: a≥5 odd, gcd(t,u)=1, gcd(c,d)=1, p^b<q, a<c and 2^(a−2)|t−u.
- Finitud850.lean, primitive_first: gcd(a,b)=1 under the first equation and q prime.
- Puente23.lean, puenteFuerte23: normalized B=b/gcd(b,d), D=d/gcd(b,d), gcd(B,D)=1, 6|B.
- Descenso850.lean, descenso850: p>10^8, t<2p, 3^t<q, 26bu<c, and determinant facts.
- IndiceTotal23.lean, indiceTotal: 2(bc−ad)|q−1, proved via exact multiplicative order.
- Reps60.lean, project: initial projective coverage; Proyectiva60 and Bits60 prove the original local tests. Estructura850.lean connects the named residual family to this descending structure.

These were read from the prior authorized source package, not inferred from user-chat summaries. The archived reports are included separately; they are evidence of an earlier build, not a new verification of Mathlib files.

## Local modular sieve soundness

For any m, put A=gcd(B,m), r=m/A, beta=B/A. Since gcd(beta,r)=1, the normalized label z in [0,r) is determined by beta*z≡D mod r. Choose S≡z mod r coprime to A. Then BS≡DA mod m, hence bS≡dA. Let J≡Ac−Sa mod m. If a prime dividing m and A divided J, it would divide a and b, contradiction; similarly a prime dividing m and S and J would divide c and d. Also gcd(E,u)=1 for E=t−u. Every actual solution therefore satisfies the gcd filters.

At l>3 with l<p<q and l−1|m, X=2^a p^b and Y=2^c p^d are units and X+1 is a unit. The original equations imply Y+1=3^E(X+1)^u. Reducing the exponent relations modulo l−1 gives Y^A=2^J X^S. Logic50.powerPeriod, powerCongruent and localIdentity check the modular exponent algebra. The finite-field orbit restriction arises because G=gcd(A,l−1), J+Sa≡0 modulo G, and S is coprime to G. Thus all possible x are in 2^(-J/S mod G) times the subgroup of G-th powers. Stage49.orbitLog proves the cancellation behind this. The fresh code evaluates this orbit by direct powers rather than logarithm tables.

If l|J, l|m and l−1|m, Bezout for A,S and bS≡dA, J+Sa≡Ac imply l|(bc−ad). Since 2(bc−ad)|q−1, q≡1 mod l, so X≡2 and Y≡3^(E+u)−1. Logic50.determinantDiv verifies the integer step. These filters are all necessary, never sufficient.

At all early periods the 2-part divides 64. Since 2^(a−2)|E, a≥8 forces E≡0 mod 64. The only possible a<8 are 5,7. The actual identity modulo 2^(a+1) and c>a, u odd give v2(E)=a−2; because b even and p odd we have p^b≡1 mod8. Modulo 2^(a+3), with c≥a+3 (from c>26bu when a is small), the finite condition becomes 3^E(2^a+1)^u≡1. BitsAudit50 checks the 32 combinations across a=5,7 and u=5,7 of the normalized 8 possible residues of E/2^(a−2); the necessary congruence is 5(E/2^(a−2))+u≡0 mod8. This independently justifies the old binary filter restricted to these periods. After the third new projection, A is always a multiple of 210; gcd(a,B)=1 and A|B force a≥11, hence 512|E, stronger than the 64 actually used thereafter (Logic50.dyadicWeak210).

For fresh prime k∤m, A'=gcd(B,mk)=A or kA, because gcd(B/A,m/A)=1. In the first case z'≡z mod r, giving k affine children z+i r; in the second z'≡kz mod r, giving one growing child. Logic50.gcdGrowth, affineLabel, growingLabel and affineDigit formalize these calculations. FullCoverage50 checks the finite coverage for every refinement, including the 13 additional classes eliminated by 17. FinalChain50 is a formal conditional theorem composing these properties and finite row exclusions.

## Analytic cap

The original weighted formula of Matveev 2000, Theorem 2.1 (DOI 10.1070/IM2000v064n06ABEH000314), was freshly reviewed in Stage49. Its specialization uses independent logarithms of 2,3,p and a weighted parameter bounded by 12b. Stage49 derives the real inequality b<1+13.1e9 log(60b), and checks exact rational Taylor estimates and tangent inversion to b<420e9. B≤b. No floating point bound is used in the contradiction; the C++ floating point heuristic only orders test factors and never decides an exclusion.

## Remaining verification

The new route no longer needs the Stage45 tree that reduced to 16 roots, any CAP in that tree, nor the Stage46–48 fixed-a computations. Every root and refined chart on the new path is independently enumerated, with all representatives checked and no LIMIT or missing row. The 1,146 old exclusions were rerun with weaker arithmetic requirements. The final conditional Lean theorem explicitly names eight exclusion-table premises, Refines, A|B, the initial chart and analytic cap. To make a fully self-contained Lean theorem, supply certified implementations of those finite exclusion computations and freshly recompile the Mathlib structural lemmas and connect the real-analytic cap. No solution of the general Erdős #850 is asserted.
