# Joint images across external primes: one exponent vector, not unrelated local roots

Continuation of [PR 274](../relative_primary_subgroups/README.md). Even the relative subgroup test at a single external prime only checks a projection of the integer exponent lattice. An actual matching pair must use **the same exponent changes at all primes simultaneously**. We construct an exact finite joint-image test for any fixed support and any selected set of external prime-primary components. It may discard masks that pass every individual relative subgroup test in the selected set. It neither claims that the joint relaxation is globally sufficient nor resolves #850.

## 1. The joint image of an affine exponent lattice

Fix ordered support sets S_i and a projected mask z_i modulo ell^k. For a selected primary prime r, PR 274 gives an exact affine integer lattice for the support congruences and the mask (if r=ell):
```
 z_actual = z0_i + G_i w_i,     w_i in Z^s_i.
```
The columns of G_i include both the transformed pivot/free generators and the modulus-times-coordinate-unit generators. For different r use the appropriate respective lattice and mask rule from PR 274.

Now select external primes q_j. Let r^h_j be the exact r-part of q_j−1 (ignore h_j=0). Project each unit in F_(q_j) to its r-Sylow subgroup and take logarithms relative to a generator. For position i, let d_(i,j) be the row of such logarithms of the supporting primes. For a proposed center residue t_j modulo q_j, the necessary target log is
```
 b_(i,j) = log((t_j+i)/(N+i)) in the r-primary subgroup.
```
Here t_j+i must be nonzero modulo q_j; the denominator is a unit because the prime is external.

All these target logs have to satisfy the **single common** system
```
 (d_(i,j) G_i) w_i = b_(i,j) - d_(i,j) z0_i  mod r^h_j
             simultaneously for every j.
```
Allowing a different w_i for each q_j is precisely the loss in the previous separate relative coset tests. The joint system is exact for the selected primary congruences and log targets. It is not a claim that the resulting exponent vector also produces the entire matching integers.

## 2. Exact finite image membership

Put H=max h_j and m=r^H. Multiply each row and its corresponding target by r^(H−h_j). Over Z/mZ diagonalize the resulting coefficient matrix A with invertible U,V, as in PR 269:
```
 U A V = diag(r^v_1,...,r^v_t,0,...,0),  v_j<H.
```
The target vector b is in the image if and only if each pivot coordinate of U b is divisible by r^v_j and every subsequent zero-row coordinate vanishes modulo m. Necessity follows from the diagonal equation. Conversely each pivot divides its right-hand side, so choose the required transformed coordinate by exact division; arbitrary free coordinates may be zero. Invert the column transformation to recover a solution. Hence the conditions are exact finite congruences on the target labels, not a heuristic rank condition.

One can precompute these equations: a row of U scaled to the original moduli becomes a linear equation on the external targets, with the appropriate right-hand-side offset. Testing a new target then needs only integer modular dot products. The distinction between joint and separate image is strict even for the column (1,1) modulo 2: both coordinate projections are full, but their simultaneous values cannot be (0,1).

For several primary primes r the same construction applies independently. Their integer exponent constraints can be combined by coordinatewise CRT as in PR 274. The implementation and experiments below deliberately use **only r=2** to isolate the new cross-prime strengthening from the earlier 2+5 effect.

## 3. Finite branching on actual center residue signatures

For each external q with h=v_2(q−1)>0, compute exactly the set of triples of target 2-primary logs
```
 (log((t−1)/(N−1)), log(t/N), log((t+1)/(N+1)))
       for t=2,...,q−2.
```
The generator and each supporting-prime logarithm are checked by modular exponentiation. Distinct t values giving the same triple may be merged; the relaxation does not require the residues at distinct external primes to coincide (they can be combined by CRT). It requires the exponent vectors producing their primary targets to be consistent.

For a fixed parity mask triple, first filter each q's signatures by the separate affine subgroup-image constraints of PR 274 at that prime. If a single q has no signature, it is an individual obstruction and is counted separately. To find a genuinely joint obstruction, every such list must initially be nonempty.

Order the primes with small signature lists first, and progressively append their signatures. At each step impose the **joint** image-membership conditions of Section 2 for each of the three positions. This is a finite branching process. If its frontier is empty, the mask is impossible, irrespective of the numerical height of a partner. If a prefix exceeds the allocation cap (10,000 states), that prime is skipped and the prior exact frontier is preserved. The run stops after at most 25 accepted primes; surviving states are explicitly open. An optional deletion audit removes unnecessary primes from a found contradiction, retaining the prime whenever the smaller computation cannot certify emptiness. This yields a compact finite obstruction.

For parity masks we also have the standing pairwise Størmer constraint from THUE_RANK: at least two positions have nonzero parity mask in a nontrivial match. We deliberately retain even the few masks that might be removed by other prior tests. Thus any surviving mask is only an open candidate for this particular relaxation.

## 4. Verification and scope

The Python implementation compares joint image membership against independent brute enumeration of finite-ring images. It verifies the modular diagonal identity, exact log maps and target congruences. It tests the hard support N=7014144371276872831 from PR 274 with 2-primary constraints alone, plus a few diagnostics that previously required higher masks or other methods. Factorizations/primality are inherited from the earlier certified routines. Every excluded mask is an arbitrary-height exclusion for that mask; a support is excluded only when **all** its masks are excluded and none was skipped due to the global mask cap.

Lean verifies the exact single-pivot solvability criterion, the elementary fact that incompatible common targets cannot be realized by one vector, and the linear-combination/prefix necessity rules. No spectral inequality or GRH is used. The full linear system is checked by explicit modular arithmetic in the program, not claimed to be formalized in its entirety.

There is still a gap from these finite relative tests to global #850: some joint images may remain nonempty, and even all finite compatible log signatures are not sufficient to exhibit the actual ordered support triples. This note provides a strictly stronger and mathematically controlled way to attack those surviving masks without indiscriminately lifting every exponent in each coordinate.
