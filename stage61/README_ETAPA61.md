# Stage 61 — inverse orientation: exact arithmetic and uniform rough-power restrictions

## Scope and previous closure
Stage60's final independent computations exclude the remaining cubic/nonic descending labels conditionally on the previous reductions and correctness of the bulk arithmetic. The archived full run and Lean coverage report are in stage60/verified_closure. Stage57's separate genuine rebuild for u=5,7 is still pending. The inverse orientation c<a and d>(u+2)b is a distinct unresolved branch of Family850; arbitrary matching prime-support triples can be much more general still (see the [original statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/850.lean)). No reduction from arbitrary triples to Family850 is asserted.

## 1. Uniform primitive rough exponents from Bennett
Bennett, Products of consecutive integers, Bull. London Math. Soc. 36 (2004), 683–694, Theorem 1.1 ([DOI](https://doi.org/10.1112/S0024609304003480), [author PDF](https://personal.math.ubc.ca/~bennett/B-BLMS.pdf)), implies that if m≥17, s=0 or1, and k≥3, then m(m+2^s) cannot be 2^A 3^B X^k. The largest possible m in the theorem for s≤1 is 16. The exact restricted corollary is the explicit proposition BennettSmallGap61, not a new Lean axiom.

Thus in ANY three consecutive integers ≥17, for every k≥3 at most one member can have a kth-power rough part after removing powers of 2 and 3. Equivalently for any pair among them, the gcd of their prime multiplicities outside 2,3 cannot be ≥3 (empty non-2,3 support is allowed as a kth power of one). When one member is 2,3-smooth, neither other member can have a rough part that is a kth power for any k≥3. PrimitiveRough61 proves the statement, including the general product-of-exponents form.

Applied to 2^c p^d+1=3^t q^u with p≥5, q positive, c≥3, d>0, u odd and u≥3, this gives **gcd(d,u)=1**, in either orientation, and without the restriction u=5,7 of Stage42. If a common divisor k≥3 existed, both consecutive entries would be rough kth powers. This uses only the cited literature corollary, not a proof of Bennett's theorem in Lean.

## 2. Inverse normalized p/q digits, exact integer arithmetic
Retain r=1, X=2^a p^b, Y=2^c p^d, T=t-u, with b divisible by 6, d odd and a>c, d≥3b. Let g=gcd(b,d), B=b/g, D=d/g and J=aD-cB>0 (the sign is opposite to the descending determinant). Then
    2^J Y^B=X^D,
and since B is even and D odd,
    2^J (1-3^t q^u)^B = -(1-3q)^D.
In particular q^u divides 2^J+(1-3q)^D.

Define Qq=(2^J+1)/q, an integer. The normalized first and second digits are
    Qq ≡ 3D (mod q),
    2Qq - 6D + 9D(D-1)q ≡ 0 (mod q²).
These are the inverse signs and falling factorial, distinct from Stage46's descending Qq≡-3D and D(D+1). The congruences follow directly from the exact two equations and u≥3; no assumption 3^t<q² or 2J|q−1 is used.

InverseBound61 proves 3d<q, hence 3D<q, using only elementary integer comparisons, p≥5, b≥6, q>p^b, 2u<t<2p, and the second equation. Therefore **D=(Qq mod q)/3** is an unambiguous recovery. Rigidity61 further shows q² does not divide 2^J+1 and q is not a base-2 Wieferich prime (if q is odd).

For the p-side put P=p^b, U=2^a, V=2^c, H=p^(d-b), C=3^T. The exact source equation is
    P H V+1=C(1+P U)^u.
It gives C=1+P Qp for an integer Qp, with
    Qp+u U ≡ 0 (mod P),
    2Qp+2u U-u(u+1)U² P ≡ 0 (mod P²).
These hold for d≥3b, which follows from the inherited inverse inequality. No additional p-adic divisibility premise is assumed. InverseFamily61 derives the normalization, both first and second q/p digits, D recovery, the inequality and coprimality from the explicit prior hypotheses on p,q,a,b,c,d,t,u. All these real conclusions are congruences, not contradictions.

## 3. Correct inverse projected filter and uniform initial survey
The binary condition changes since c<a: 3^T≡1+2^c modulo 2^(c+1). The inherited 2^(c-2)|T is exact; 2^(c-1) does not divide T. InverseDyadic61 proves this and the finite projected necessary filter: if the T residue is not 0 modulo the dyadic part, the possible small exponent is c, not a. The determinant check becomes j≡A*c modulo gcd(n,S). InverseFilter61 proves the coprimality and dyadic acceptance from the original equations. It does NOT use the descending-specific q=1 determinant filter, 3^t<q, E≡0 mod 8 or the descending analytic cap on B.

Also gcd(d,u)=1 implies gcd(D,u)=1 and therefore gcd(S,gcd(u,M/A))=1 for normalized chart A=gcd(B,M), (B/A)S≡D mod M/A. This gives a new uniform arithmetic rejection test.

We enumerated ALL odd exponent residues u mod M, not just small actual exponents; no upper bound on u is assumed. Results:

| Period M | Chart labels per u | Total labels | Rejected by coprimality | Excluded by direct residue tests | Witnesses | Limits |
|---|---:|---:|---:|---:|---:|---:|
|840|192|80640|4080|0|76560|0|
|2520|576|725760|36720|24|689016|0|

Every normalized chart and odd exponent residue was processed. Exact label counts and coprimality rejection counts were checked independently in Lean. InverseSieve61 verifies all 24 direct exclusions with the independent native Lean checker (no descending determinant filter). Independent direct subgroup exponentiation verified all 76,560 witnesses at M=840 and a reproducible 10,000-witness sample at M=2520. Every label, primitive representative and coprimality classification was independently audited. The status tables are provided as one line per odd u, in lexicographic (A,z) order: W=modular witness, C=coprimality exclusion, X=field exclusion, L=limit. Witnesses are NOT integer solutions. These numbers show that simply enlarging the inverse projected period is much less effective than in the descending orientation; the simultaneous higher p/q digits or other new global restrictions should be the focus.

## Reproducibility and axiom scope
Lean 4.24.0, Std only. Compile PrimitiveRough61, InverseLifts61, InverseBound61, InverseBridge61, InverseFamily61, Rigidity61, InverseDyadic61, InverseFilter61, InverseSieve61, CountInverse61 in this order; the last four use previous Stage50, Stage51 and Stage55 module paths. All fresh reports are included. No sorryAx or custom axiom. Bennett is a named external theorem parameter only. Finite checks use native_decide.

The C++ source uses the existing sibling stage59/sieve59.cpp for exact finite-field tables. Build g++ -O3 -std=c++17 inverse61.cpp -o inverse61. For each M in 840,2520 run ./inverse61 M 100000 8 i for i=0,...,7, writing rootM_i.csv. Then python audit_inverse61.py reproduces the full count and direct witness checks. The ZIP provides status maps, all excluded rows, witness samples and hashes for the complete reproducible raw tables.

The next goal is an inverse-specific analytic height bound (the descending Matveev cap does not transfer directly), and coupling the p- and q-adic recoveries rather than relying on coarse local witness existence.
