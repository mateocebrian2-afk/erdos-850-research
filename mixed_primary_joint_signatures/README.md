# Mixed primary joint signatures and finite-depth barrier

Follow-up to [PR 275](../joint_external_order_lattice/README.md) and [PR 274](../relative_primary_subgroups/README.md). This is a fixed-support exclusion technique, **not a proof of Erdős #850**. It combines different primary orders without allowing the common center residue to vary between those orders. A pairwise propagation algorithm can avoid many costly prefix joins.

## 1. Exact mixed image

Fix an integer center N and the three supports S_i of N+i, i=-1,0,1. If a distinct M gives identical coordinate supports, there exist integer exponent differences z_i, with M+i=(N+i) product(p^z_ip). For each support prime q not belonging to S_i, M≡N mod q (for q=2 the unit group is trivial). Consequently the corresponding multiplicative logs of z_i vanish. We retain these equations at a finite set of selected primary primes r.

For a fixed parity mask, each selected r has the affine lattice of PR274
```
z_i = a_(r,i) + G_(r,i) w_(r,i),   w_(r,i) integral.
```
For r=2 the parity is prescribed; for other r it is not prescribed. Each lattice is exactly the solution set of the selected support congruences, including the primary mask when present. Its generator matrix includes the original-coordinate multiples of the modulus, not merely the transformed-coordinate generators.

At an external prime q, let r^h exactly divide q-1. Let d_(q,r,i) be the vector of discrete primary logarithms of the support primes. For a common residue m≠-1,0,1 mod q form
```
t_(q,r,i)(m) = log_{q,r}((m+i)/(N+i)).
```
The allowed tuple for q contains those three labels for **every** selected r|q-1, all formed from the same m. Restrict its entries to their corresponding individual affine images; at omitted primary factors require membership in the raw support subgroup. In particular a primary order absent at q contributes no constraint, rather than a spurious equation.

Choose one such tuple per q. For each fixed (r,i), stack all equations
```
d_(q,r,i) G_(r,i) w_(r,i) = t_(q,r,i) - d_(q,r,i) a_(r,i)   mod r^h.
```
Scale to the largest primary modulus and use modular diagonalization. Row transform U provides exact membership equations on the selected labels. This handles arbitrarily many external primes without assuming independence of the same exponent vector at different primes.

Conversely, if every stacked primary system is solvable, for each r it gives an integer exponent vector satisfying the selected equations. Let H_r be the maximum depth of support, parity and external equations. All these systems depend only on z_i mod r^H_r. By coordinatewise CRT the separate solutions can be combined into a single integer exponent vector satisfying the selected primary congruences. Thus the joint membership test is exact for **those selected components**. The raw subgroup constraints at omitted components only relax the remaining equations; no sufficiency is claimed for them, or for the original problem.

Choosing one residue per q and one vector per r independently is *not* enough unless all residue choices agree across r. A simple finite example uses local options {(0,0),(1,1)} at the first prime and {(0,1),(1,0)} at the second, both individually realizable via CRT mod 2 and 3. If the rows at the two primes require the same component labels, both projected systems are feasible separately but the joint one is empty. The exhaustive audit also tests 70 random mixed systems against all integer vectors modulo 6.

## 2. Sound pairwise propagation

For each pair of external primes precompute the exact two-row membership constraints, then remove a tuple whenever no tuple at the other prime is compatible. Repeat until stabilized. Every true global solution survives a single deletion: its own tuple at the second prime is a witness. Induction proves soundness of any sequence of deletions. An empty table is a certificate of impossibility. A nonempty fixed point is not generally sufficient (e.g. an odd cycle of Boolean inequality constraints), so we still use the full joint image when necessary. We restrict propagation to the first 24 informative tables and prefix branching to capped states; a skipped table or state cap never means exclusion. A singleton affine image, already individually checked, need not be included because it is independent of the free variables.

## 3. A finite barrier for bounded selected orders

This is a useful limitation even for the stronger joint method. Fix depth caps H_r and let L=product(r^H_r). At all external q, truncate the primary log to its first min(H_r,v_r(q-1)) digits. Their combined character has order d=gcd(L,q-1). Drop the additional raw subgroup conditions at omitted factors for this particular theorem.

For **each** common integer exponent vector z, the three shifted units have three prescribed character labels. The character expansion in [PR273](../finite_local_coset_cutoffs/README.md), based on the classical Weil bound, uses only a character of exact order d; d need not be a prime power. Its uniform lower bound for the number n of simultaneous residues is
```
d^3 n >= q - K_d - C_d sqrt(q),
K_d=4d^2-1, C_d=2(d-1)(d^2-d-1).
```
For d=1 all q-3 residues work. For d>=2, if q>K_d and (q-K_d)^2>C_d^2 q, **every** triple of labels occurs. This holds for every z simultaneously in the sense that for each z there exists some residue m(q,z). Therefore such a prime imposes no new condition on the common exponent vector in the bounded-character relaxation, even when it is tested jointly with all smaller primes. For any finite collection of external primes the residue choices can also be joined by ordinary CRT on M, independently of the exponent CRT.

Hence all discriminating external primes for fixed L in this relaxation lie in a finite range q<Q_L (use actual d where possible); any number of further external primes beyond that cutoff cannot remove a surviving vector. The uniform conservative cutoffs checked by integer arithmetic are:

| L | Q_L |
|---:|---:|
| 6 | 84,386 |
| 10 | 2,567,202 |
| 15 | 34,247,702 |
| 30 | 2,540,368,802 |
| 210 | 336,561,113,095,202 |

The statement does **not** give a finite cutoff for arbitrarily deep primary logs or for the extra relative-subgroup conditions with unbounded index. Nor does it force the chosen residues to be actual monomial values over the integers. To go further, one needs increasing depth, unbounded subgroup information, or a genuine global constraint. This explains why repeatedly testing more primes at a fixed bounded character order alone cannot solve the general problem.

## 4. Reproducible diagnostics

The initial tests use external q<=500, parity mask degree 2, and selected primary sets (2), (2,3) and (2,3,5,7). Both large examples are factored and prime-certified by prior stages. Results below include arc propagation. Each cell gives individual / arc / still open counts.

| N | masks | (2) | (2,3) | (2,3,5,7) |
|---:|---:|---:|---:|---:|
|415|1|0 / 0 / 1|0 / 0 / 1|0 / 0 / 1|
|6769|4|3 / 0 / 1|4 / 0 / 0|4 / 0 / 0|
|799|1|1 / 0 / 0|1 / 0 / 0|1 / 0 / 0|
|7014144371276872831|7|0 / 1 / 6|7 / 0 / 0|7 / 0 / 0|
|10000000000000000297649|7|4 / 3 / 0|7 / 0 / 0|7 / 0 / 0|

These are alternative proofs for centers previously certified, not new global ranges. In particular three masks of the last center that needed prefix joining in PR275 are now excluded by arc propagation alone. The extra 3-primary equations already exclude all seven masks of each high support individually. The center 415 survives this relaxation, but its original fixed-support case was previously excluded by certified Thue equations in PR271.

## 5. A genuine six-prime mixed-only obstruction

The bounded search found N=1725, with exactly six support primes:
```
1724=2^2*431,  1725=3*5^2*23,  1726=2*863.
```
Consider the parity mask ((0,0),(1,1,1),(1,1)) in the displayed order of bases. At the external primes q=(127,109,67,73), the common-residue option counts are (6,7,8,10), giving 3360 combinations before joint constraints. The 2-primary and 3-primary projected systems are each consistent, **even using projections of these same locally admissible mixed tuples**. Nevertheless they have no common tuple.

For independent verification, avoid discrete logarithms and diagonalization entirely. Enumerate the actual exponent differences modulo 8 and 27 respectively, filtering the support equations and parity at 2. At each external q project a ratio to its primary multiplicative residue by raising it to (q-1)/r^h. For each of the six (r,i) combinations the resulting four-prime image cardinalities are (4,8,4,243,2187,243). Enumerating all residue tuples leaves 1728 combinations compatible with the 2-primary images, just 3 compatible with the 3-primary images, and **zero** compatible with both. Independent JavaScript enumeration agrees with the direct Python multiplicative audit.

For the three ternary-compatible combinations, the right-position binary labels across the four primes are respectively
```
(126,76,66,63), (126,76,66,10), (126,76,66,10).
```
The entire right-position binary image is
```
(126,76,66,22), (126,76,66,51),
(126,33,66,63), (126,33,66,10).
```
These two lists are disjoint, a short terminal certificate checked by Lean. The generation of the two lists is independently checked by exhaustive finite enumeration, not formalized in Lean here. This is stronger than an obstruction in only one primary component or a local test at an individual q. It rules out this particular rank-six parity class, rather than the entire rank-six case or all parity classes at N=1725.

## 6. Verification

`python3 mixed_primary_joint_signatures/check.py` tests 140 exact single-primary images, 70 mixed CRT common-option systems, five integer character cutoffs, the independent 3360-combination rank-six audit, and the support diagnostics. It also searches a bounded set of arithmetic supports for a strict mixed-only interaction and reports either a certificate or a negative search; it does not infer a theorem from the search. Lean verifies CRT construction from Bezout, the strict mixed example, local compatibility, arc soundness, a triangle counterexample to sufficiency of arc consistency, the disjoint terminal certificate at N=1725, and its numerical factorization identities. The analytic character-sum input and completeness of the full Erdős reduction remain outside Lean. 
