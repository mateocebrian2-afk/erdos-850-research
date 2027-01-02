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


## 5. Verified strict gains, including joint closure of a large support

[CI 53334759250](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53334759250) passed 105 direct finite-image audits and five named Lean lemmas (standard axioms only).

| Center N | Initial parity masks | individually excluded | jointly excluded | remaining |
|---|---:|---:|---:|---:|
| 7014144371276872831 | 7 | 0 | 1 | 6 |
| 415 | 1 | 0 | 0 | 1 |
| 799 | 1 | 1 | 0 | 0 |
| 6769 | 4 | 3 | 0 | 1 |
| 10000000000000000297649 | 7 | 4 | 3 | 0 |

All these are method comparisons on previously considered supports. The high center in the last row was previously excluded via cubic masks in PR 270; we have now independently closed it using **only the 2-primary component and parity**. Its three exponent-mask classes not excluded by any one of the tested primes were rejected by their joint images. For the first such mask, the deletion audit leaves the five primes (17,401,137,13,29), each with two separately possible target signatures; joint prefix counts are 2,4,8,16,0. This is a true height-independent complete fixed-support closure, not a new exclusion interval or a proof for arbitrary supports.

For the other high center, N=7014144371276872831, the purely 2-primary variant excludes one of the seven parity masks although **none of the seven fails any individual external-prime test in the selected scan**. (The stronger 2+5 proof in PR 274 already closes this center.) The original 24-prime joint contradiction for that mask shrinks to just two primes, 241 and 193, with four and eight separate signatures respectively. Their common image contains no compatible pair. We give an independent transparent modular explanation below.

### Concrete two-prime incompatibility for the first hard-center mask

Use the ordered supports of PR 272. The mask in question is
```
 left   (0,0,0,0,0,0,1,1,1,1)
 center (0,0)
 right  (1,0,1,1,0,1,0,1,1,1)
```
The 2-primary logarithm rows on the left bases (2,3,5,7,11,13,17,19,204751,3531757) at q=241 and q=193 are respectively
```
 a = (14,6,10,1,9,15,15,5,13,8) mod16
 b = (34,20,1,40,55,13,31,17,57,36) mod64.
```
The generators are 111 and 125 in their respective Sylow groups. The supporting primes 41 and 493710450572033 give the respective rows
```
 s = (6,1,2,1,5,1,7,7,5,7) mod8
 t = (202,1,121,74,51,165,213,49,125,151) mod256.
```
Both s·z and t·z vanish modulo their moduli for the actual left exponent changes z. Direct subtraction modulo 4 gives
```
 a+b-s-t = (0,0,0,2,0,2,2,2,0,2) mod4.
```
The prescribed left parity mask therefore implies the **coupled relation** a·z+b·z=2 mod4.

Here are all individually admissible signature triples at the two external primes, computed both by the exact joint-system program and independently by direct Sylow subgroup image generation in JS/BigInt:
```
 q=241: (11,0,2), (7,0,6), (7,0,14), (11,0,10).
 q=193: (21,0,28), (57,48,8), (57,8,32), (45,24,28),
        (9,56,0), (13,40,12), (53,16,12), (9,32,40).
```
Every first coordinate at 241 is 3 modulo 4 and every first coordinate at 193 is 1 modulo 4. Their sum is therefore 0 modulo 4, contradicting the necessary value 2. Thus not one of the 32 pairings can come from the same left exponent vector, despite both single-prime lists being nonempty. The independently generated joint image confirms that every incompatibility in this two-prime example already occurs at the left position.

## 6. General bounds on branch growth

For a fixed selected primary prime r and maximum required depth J (at least the mask depth and support depth), an affine position lattice modulo r^J has exactly r^(sum_j(J-s_j)) elements, where s_j are the transformed divisibility depths after incorporating the mask (take s_j=0 for unrestricted coordinates). Every sequence of external primary signatures is an image of these finitely many exponent vectors, so the number of jointly realizable sequences is bounded by the product of those three lattice cardinalities. In particular it need not grow as the product of the independent signature-list sizes as more primes of bounded depth are added.

There is also a short-row witness principle for a **fixed** proposed signature assignment: after scaling every equation to modulus r^J, regard its coefficients together with its right-hand side as an augmented row over Z/r^J. The submodule spanned by augmented rows in n variables has at most n+1 generators (by the same local-ring diagonalization). A subset of the original rows can be chosen to generate it: choose a basis of the module modulo multiplication by r from the original rows, and lift; nilpotence of r and iteration of M=T+r M show these rows generate the whole module. Every solution of that subset thus solves every row. An inconsistent assignment has an inconsistent subset of at most n+1 rows (counting any support/mask rows already included). This does **not** bound the number of primes needed to cover all choices of local signatures, but it explains why searching for small joint certificates is worthwhile.

The procedure is uniform in the unknown partner's height and in a supplied ordered support. It still leaves open masks on some of the diagnostics and does not provide a uniform exclusion of every possible support.
