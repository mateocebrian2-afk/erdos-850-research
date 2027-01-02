# Complete finite cutoff for the fixed-degree local coset relaxation

Continuation of [PR 272](../eighth_power_fiber_closure/README.md). We establish a uniform finite cutoff for **all** prime-power tests of the full-unit-coset relaxation used in PRs 270–272. In particular, if a mask survives the complete finite test suite, checking extra external primes or deeper powers at the same degree cannot eliminate it. One must change the degree or introduce information not present in the relaxation. We demonstrate this rigorously on the hard support closed in PR 272. This is a limit theorem for the method, not a proof of global injectivity.

## 1. External primes: character count and explicit cutoff

Fix a degree L=ell^k, a prime q≥5, and d=gcd(L,q−1). For three prescribed nonzero unit L-th-power cosets in F_q, let n denote the number of x for which x−1,x,x+1 lie respectively in those cosets. If d=1 all units belong to the same coset and n=q−3.

For d>1 choose a multiplicative character chi of exact order d. Expanding each coset indicator as the average of its d character powers gives a sum with d³ terms over x∉{-1,0,1}. The all-zero exponent tuple contributes q−3. For nonzero exponent tuples let s count the nonzero exponents (the active shifted linear factors). The associated polynomial has s distinct roots and is not a d-th power, because each nonzero exponent is strictly below d. We use the classical [Weil character-sum bound, original 1948 paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC1079093/) in its distinct-root form (as stated for example in the research paper [Character Sums and Root Finding, character-sum estimates](https://pure.mpg.de/rest/items/item_3120450_1/component/file_3120452/content#page=5)): the complete sum has absolute value at most (s−1)sqrt(q).

The following refinement uses the sum of the active exponents modulo d.

* s=1: the complete sum vanishes. Removing the two inactive positions costs at most 2.
* s=2: if the active exponents sum to zero, the complete sum has absolute value 1 (the map (x−r)/(x−s) is a bijection from F_q minus one point to F_q minus the point 1). Removing the inactive position costs 1. Otherwise use sqrt(q)+1.
* s=3: if the sum of the exponents is zero modulo d, apply x=r+1/t at one active root. The denominator contributes a d-th power; the remaining two factors have two distinct roots. Weil bounds the complete sum over t by sqrt(q), and omitting t=0 costs 1. Otherwise use 2 sqrt(q). No inactive roots need removal.

For s=2 there are 3(d−1) zero-sum tuples and 3(d−1)(d−2) other tuples. For s=3 there are (d−1)(d−2) zero-sum tuples (choose two nonzero residues whose sum is nonzero) and (d−1)^3−(d−1)(d−2) other tuples. Consequently, writing
```
 C_d = 2(d-1)(d²-d-1),
 K_d = 4d²-1,
```
the exact lower bound is
```
 d³ n >= q - K_d - C_d sqrt(q).
```
All character phases contributed by the prescribed cosets have absolute value one, so this is uniform in the three cosets.

It follows that all coset triples occur whenever q>K_d and (q−K_d)²>C_d² q. Let Q_d be the first integer satisfying those strict tests. The polynomial on the left minus the right is increasing from this point (its derivative is 2(q−K_d)−C_d²≥0 there). The conservative cutoffs below are checked by exact integer arithmetic, and Lean verifies the bound's numerical monotonicity.

| d | C_d | K_d | Q_d |
|---:|---:|---:|---:|
|2|2|15|26|
|3|20|35|468|
|4|66|63|4482|
|5|152|99|23302|
|7|492|195|242454|
|8|770|255|593410|
|9|1136|323|1291142|
|16|7170|1023|51410946|

For a given degree L and external prime q, use the actual d=gcd(L,q−1), not L whenever it is larger. Thus once q≥Q_d there is **no** obstruction from the full-unit cosets modulo q, regardless of the support or mask. Below Q_d the exact set B_d of primes q≡1 mod d for which at least one coset pattern is absent can be enumerated finitely. The C++ scanner enumerates precisely these primes for d=2,3,4,5,7,8,9. A sliding character-label window marks all d³ patterns or scans every admissible x. It uses exact integer arithmetic, prime factor sieve and character multiplicativity; Python independently checks all negative cases, all primes in the small-degree ranges and sampled positive cases in larger ranges. This determines **every potentially discriminating external prime** for these character orders.

## 2. Finite depth at every prime

For each coordinate i, a projected mask z_i modulo L determines both an expected valuation class t_i = v_q(N+i)+z_iq modulo L when q is in the support, and a q-adic unit target obtained by removing the q-part and multiplying the remaining prime bases to their mask powers. The local rule is exactly PR 270 §2: a coordinate outside the support must be a unit, a coordinate in the support must have positive valuation in its prescribed class, and its remaining unit must lie in the prescribed unit L-th-power coset. At a finite modulus q^s, a zero residue has truncated valuation s and no tested unit; all other valuations/unit cosets are tested at their available precision.

Define the stabilized **unit precision** b as
```
 b=1               if q!=ell,
 b=k+1             if q=ell is odd,
 b=k+2             if q=ell=2.
```
For any unit, its L-th-power coset modulo q^s is determined by its reduction modulo q^min(s,b). For q!=ell, the kernel of reduction to F_q has q-power order, on which the L-th power map is a bijection. For q=ell odd, the cyclic unit group modulo q^s has order (q−1)q^(s−1); the image of the q^k-power map has index q^min(k,s−1), stable as soon as s≥k+1. The preimage of the power subgroup at the stabilized depth contains the higher power subgroup and has the same index, hence they are equal. For q=ell=2, the group at s≥3 is C_2×C_(2^(s−2)); the corresponding index 2^(1+min(k,s−2)) stabilizes at s=k+2. The same index argument applies. The small depths are dealt with by taking min(s,b).

**Finite-depth theorem.** Fix the masks. The existence of a compatible q-adic center (with finite positive valuations at supported coordinates) is equivalent to passing the local test at the single depth
```
 s0=b        if q is absent from all supports;
 s0=2b-1     if q occurs at one position;
 s0=2b       if q=2 occurs at both endpoints.
```
In particular testing deeper powers adds nothing to the existence question. The implication from a q-adic center to a finite test is immediate. For the other implication:

* External prime: all three units are already known to depth b; preserve that residue and lift freely.
* Unique supported position i: if its truncated valuation t<b, it is exact, and s0−t≥b exposes its full unit coset. Preserving the residue mod q^s0 guarantees all three tests. If t≥b (including a zero residue), the other two positions' units are fixed by M≡−i mod q^b. Choose any finite t'>=b in the prescribed valuation class modulo L, and choose a unit in the own prescribed coset. Taking M=−i+q^t' times this unit gives a compatible q-adic center, keeping the other units unchanged at depth b.
* Both endpoints at q=2: a center is odd, one endpoint has valuation 1 and the other higher valuation t≥2. For t≤b, depth 2b exposes the high endpoint unit to depth b and also the other two units to depth b. For t≥b+1 (including a zero residue), the center is fixed modulo 2^(b+1) as −i at the high endpoint i; the unit of the low endpoint after dividing by 2 is consequently fixed to depth b, as is the center unit. Choose a new finite t'≥b+1 in the high endpoint's prescribed class and a unit in its prescribed coset. The other coordinates retain their valid cosets, and the low valuation remains 1. This also covers b=1 for odd L.

This construction proves existence, not merely consistency of a sequence of truncated valuations tending to infinity. In all supported cases it explicitly chooses a **finite** valuation. At 2 a factor of one extra digit is vital because one divides the low endpoint by 2.

Thus for a given support and fixed primary degree the complete prime-power local relaxation has a finite exact test suite: every support prime at its indicated depth; the degree prime ell if external at depth k+1; and external q!=ell only where the character-order table or bound allows an obstruction, at depth 1. Other primes and deeper powers cannot improve the full-unit coset relaxation. This does not say that the exponent roots are actual ratios of integers with the required support; roots in this relaxation are arbitrary local units. A stronger subgroup/exponent-lattice constraint is a different method.

## 3. Application to the hard support

For N=7014144371276872831, PR 272 leaves seven degree-2 masks and 273 degree-4 masks before the decisive degree-8 lift. We will verify that the degree-2 and degree-4 survivors pass the **complete finite suite just proved**, not only the particular prime powers used in that PR. For ell=2, the 2-adic depths are 6 and 8 respectively, and for every odd support prime the depth is 1. At those odd support primes the projected order equations already give the correct unit cosets for the two other positions at the residue M=N mod q; the own coordinate is zero at depth 1. The code checks every such prime directly, including those much larger than the previous modulus search limit. It also checks all genuinely obstructing external primes for d=2 or 4 (using the exact computed tables, and the actual gcd(L,q−1)).

Thus if these checks pass, the remaining masks cannot be removed by **any** additional individual full-unit prime-power coset tests at their fixed degrees. The necessity of raising the degree in this example is then mathematically established. The local choices can be combined over any finite set of coprime moduli by CRT; this does not assert an actual common-support integer or a common integral exponent vector. 

## 4. Verification

The exact scanner, independent Python coset count, finite-depth regression checks and complete-suite test of the hard support are reproducible from CI. Lean verifies the coefficient arithmetic, positivity of the count under its explicit premise, monotonicity of the integer cutoff, finite-depth arithmetic and an elementary group lifting implication. Weil's character-sum bound and the standard structure of units mod prime powers are stated external inputs, not locally formalized. No spectral assumption or GRH is used. This is a rigorous limitation and optimization of the existing local method; a uniform exclusion covering all support sets still requires a stronger argument.


## 5. Verified exact prime obstructions and complete hard-support relaxation

[CI 53331197378](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53331197378) passed all 33,228 finite prime/order cases within the proved cutoffs, the independent Python checks, 1,296 depth-regression masks and all eight named Lean lemmas (standard axioms only).

| Actual character order d | Primes scanned | Bad external primes (at least one label triple absent) | Largest bad prime |
|---:|---:|---:|---:|
|2|7|4|17|
|3|43|13|283|
|4|300|38|1153|
|5|650|48|3331|
|7|3574|84|8219|
|8|12105|155|15121|
|9|16549|163|25759|

The scan is over q≡1 mod d, q≥5 and q<Q_d. For a particular L use only primes with gcd(L,q−1)=d. These exact last-prime values are much smaller than the conservative Weil thresholds. For d=2 the complete bad list is {5,7,13,17}. Independent direct-power JavaScript computations also reproduce the counts and maxima for d=2,3,4,5,7,8.

The complete test suite for the hard support gave:
```
 L=2: 7 masks survive; zero potentially discriminating external primes
      (all four bad quadratic primes already occur in the support).
 L=4: 273 masks survive; 32 potentially discriminating external primes,
      largest 1153.
```
All odd support primes passed the direct unit-character check and all these masks passed the finite depth at 2 (6 and 8 respectively). Together with the theorem, this verifies that **every one of the seven and 273 masks passes every full-unit prime-power coset test at its degree**. The success of degree 8 in PR 272 was therefore not just a consequence of testing more primes. No further prime or prime power could have eliminated these masks within the fixed-degree relaxation.

No actual solution of #850 follows from these local witnesses. The subsequent mathematical route should strengthen the relaxation itself, for example replacing arbitrary local roots by the multiplicative subgroup generated by the actual supporting primes; that can provide constraints even at primes where all full-unit coset configurations occur.
