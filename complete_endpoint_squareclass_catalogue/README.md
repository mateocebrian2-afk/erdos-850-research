# Complete endpoint closure when the center is divisible by 5

Follow-up to [PR 277](../symbolic_rank_six_signature_families/README.md). The residue catalogue originally sought to extend congruence-defined endpoint families. It led to a considerably stronger analytic result: **all** ordered two-prime endpoint supports of the stated form are unique among centers divisible by 5. There are no restrictions on the residue classes or magnitudes of the support primes. This is a partial result for Erdős #850, not a proof of the general conjecture. The two classical ingredients are Bang–Zsigmondy and Ljunggren's square-repunit theorem.

## 1. Statement

Let A,B be distinct odd primes, and let N>1 be divisible by 5, with
```
 N-1 = 2^a A^b,   N+1 = 2^f B^g
 a,b,f,g > 0.
```
For every fixed ordered pair A,B there is **at most one** such center N. The support of N itself is unrestricted, apart from 5 dividing it. In particular any rank-six collision with both endpoints supported on 2 and one other prime, and with 5 in the central support, is impossible. The same holds for any higher rank with this endpoint pattern. This statement includes primes 3, 13, 41 and the other exceptional modulus primes omitted by previous residue catalogues. No spectral, abc, GRH, height or multiplicator assumption is used.

## 2. Primitive divisor reductions

The two even endpoints differ by 2, so exactly one of a,f equals 1. Call a center left-oriented if a=1; right-oriented if f=1.

For a left-oriented center and a right-oriented center, respectively, use independent exponent names:
```
 L = 2 A^b + 1,      A^b + 1 = 2^u B^h,
 R = 2 B^g - 1,      B^g - 1 = 2^v A^k,
 u,h,v,k>0.
```
Both centers are multiples of 5. Thus A^b=2 mod 5 and B^g=3 mod 5. As 2 and 3 are nonsquares mod 5, b and g are odd.

Apply the classical [Bang–Zsigmondy theorem, original 1892 paper](https://zenodo.org/records/2131326), also stated as Theorem 2.2 in [Lucchini, Moscatiello and Spiga, Bounding the maximal size of independent generating sets of finite groups](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/00CB15A420148CB9BE84C79DA82DEB03/S0308210520000062a.pdf#page=4). In the case of t^n-1 for t>1 and n>1, a primitive prime divisor exists except n=2 when t+1 is a power of 2, and t=2,n=6. A primitive prime divisor p has multiplicative order n for t modulo p.

* For b=1, B divides A+1 and is odd, so ord_B(A)=2. For odd b>1 apply the theorem to A^(2b)-1; A is odd and 2b>2, excluding both exceptions. The primitive prime divides A^b+1 and is not 2. It therefore is B, and ord_B(A)=2b. In particular if b>1, B cannot divide A+1, which divides A^b+1; hence A+1 is a power of 2.
* For g=1, A divides B-1, so ord_A(B)=1. For odd g>1 apply the theorem to B^g-1; g>=3 and B odd, excluding both exceptions. The primitive prime is A, and ord_A(B)=g. In particular if g>1, A cannot divide B-1; hence B-1 is a power of 2.

These order identities also prove that two different centers cannot have the same orientation: the left orientation has the uniquely determined b=ord_B(A)/2, and the right orientation has g=ord_A(B). Thus a collision must contain one left-oriented L and one right-oriented R with the displayed equations.

If b>1 and g>1, B-1 is a power of 2 but 2b=ord_B(A) divides B-1. Odd b>1 is impossible. Therefore b=1 or g=1. They cannot both equal 1: the displayed equations would give A+1>=2B and B-1>=2A, inconsistent for positive A,B.

## 3. Exclude b=1, g>1

Since g is odd and B-1 is a power of 2, the positive geometric sum (B^g-1)/(B-1) is odd. It therefore equals A^k, by the right equation. The left equation with b=1 gives A=-1 mod B. But the geometric sum is 1 mod B, so A^k=1 mod B, forcing k even because B is odd.

We have obtained
```
 (B^g-1)/(B-1) = (A^(k/2))^2,   B>1, g>2 odd.
```
Use Wilhelm Ljunggren, [original 1943 paper, Satz 1, page 17](https://msleziak.com/temp/Ljunggren.pdf#page=1), which determines the solutions of (x^n-1)/(x-1)=y^2 for integer |x|>1, n>2: the pairs (x,n) are (7,4) and (3,5), with positive y=20 and y=11 respectively. See also [Broughan and Zhou, Integers 12 (2012), Lemma 4](https://math.colgate.edu/~integers/m34/m34.pdf#page=4), explicitly stating the signed-base version. Since g is odd, B=3, g=5 and A^(k/2)=11. Primality forces A=11 and k=2. But L=2A+1=23 is not divisible by 5. This excludes the branch (the two endpoints indeed recur at centers 23 and 485 without the 5 condition, illustrating why that condition matters).

## 4. Exclude g=1, b>1

Now A+1 is a power of 2, and the odd alternating sum (A^b+1)/(A+1)=B^h. Also B=3 mod 5 and A^b=2 mod 5.

### A>3

Write A=2^t-1. Since A is prime and >3, t is odd: an even t>=4 gives a proper factorization. Thus A is either 1 or 2 mod 5, from the period 4 of powers of 2. The condition A^b=2 mod 5 forces A=2 mod 5. Consequently
```
 B^h = (A^b+1)/(A+1) = 3/3 = 1 mod 5.
```
Because B=3 mod 5 has order 4, 4 divides h. In particular the alternating sum is a square. Substitute x=-A, n=b>2 odd in Ljunggren's signed-base theorem:
```
 ((-A)^b-1)/(-A-1) = (A^b+1)/(A+1) = (B^(h/2))^2.
```
Neither of the only two solutions has negative base. Contradiction.

### A=3

From 3^b=2 mod 5 we have b=3 mod 4, hence b>=3 and 3^b=11 mod 16. Since A+1=4, the quotient B^h=(3^b+1)/4 is 3 mod 4. Thus B=3 mod 4 (and h is odd). The right equation when g=1 reads B-1=2^v 3^k. Its 2-adic valuation is exactly 1, so B=2*3^k+1.

Since B=3 mod 5, this gives 3^k=1 mod 5 and 4 divides k. In particular k>=4, whence B=1 mod 9. But the left equation now implies
```
 3^b+1=4 B^h,
 1 = 4 mod 9,
```
which is absurd. Thus the last branch is impossible.

Together sections 2–4 exhaust both orientations and every odd prime A,B, proving the theorem in section 1. Notice that no upper bound on b,g,h,k was used, and the conclusion does not depend on the modular catalogue below.

## 4a. Extension to common central primes congruent to 5 modulo 8

The same argument already extends considerably beyond the central prime 5. Suppose the two proposed centers have a common prime divisor q≡5 mod 8, with the same two-prime endpoints. Assume additionally A≠3. Then no such distinct centers exist.

Indeed the left and right small-valuation orientations give A^b=-1/2 and B^g=1/2 modulo q. Both residues are quadratic nonresidues, by the supplementary laws of quadratic reciprocity: (-1/q)=1 and (2/q)=-1. Thus b and g are odd, and all primitive-order reductions of section 2 apply unchanged. The b=1 branch has only the Ljunggren candidate L=23, R=485, whose gcd is 1; it cannot have a common central prime q.

For g=1 and b>1, A+1=2^t, t odd because A is prime and A>3, and 2^t B^h=A^b+1. At the common central prime q, B=1/2 and A^b+1=1/2. Hence
```
 2^h = 2^(t+1) mod q.
```
The multiplicative order of 2 modulo q is even, because 2 is a quadratic nonresidue. Since t+1 is even, the displayed congruence forces h even. Signed Ljunggren again rules out the negative-base square repunit. This excludes every such pattern without specifying the prime q, any modulus for A or B, or the number of central support primes.

The A=3 exception is closed in section 4 when 5 itself is common. For a general common q≡5 mod 8 and A=3 the same reasoning forces h≡3 mod 4, but the final special mod-5 calculation does not automatically transfer; that case is not claimed closed.

## 5. Complete finite catalogue, useful for other central-support conditions

The original computational goal was to cover all unit residue pairs for absolute endpoint parities. For an odd modulus m divisible by 15, every unit a representing A gives an even-power group H_a=<4,a^2> mod m. The four parity cosets are 2^e a^f H_a for bits e,f. Their shifted endpoint residue tables retain all compatible parity masks of each value of N with N=0 mod 5. For a common residue n, two endpoint masks (x,y) determine the endpoint-product squareclass ((x XOR y)&1, x&2, y&2), accounting for the shared prime 2 exactly. Its injectivity among equal-support centers follows by Størmer separation, as in PR277. A pair with zero possible squareclasses has no center; a pair with exactly one possible squareclass has at most one center.

To classify all unit pairs without enumerating their full Cartesian product, first quotient by <4>. Every a' in a<4> has the same H_a and the same odd coset aH_a, hence the identical four parity tables. Two such types can further merge when their H_a and aH_a coincide. Test all pairs of distinct types, weighted by the number of unit classes in each type. This is an exact finite computation of the relaxation, not an independence heuristic.

Separately, for a 2-power modulus, enumerate supported endpoint valuations a=1,...,k+1 (the last two cover all truncated valuations with either parity) and odd-unit square cosets. Retain the full four-bit parity pair, not only its product squareclass. The same four-bit pair must pass both the odd and 2-primary tests, so intersect their masks before projecting to squareclasses. The counts for odd and 2-power residue pairs multiply under CRT. This gives a valid necessary relaxation even if additional higher exponent compatibility is not imposed across the two moduli.

For example with m=69,615=3^2*5*7*13*17 there are 27,648 reduced residue classes, represented by 560 types. Combining with modulus 256 gives exactly 12,524,124,635,136 ordered unit residue pairs in the product modulus:
```
 no possible squareclass      12,032,099,640,576
 exactly one squareclass         468,920,017,152
 two squareclasses                23,104,977,408
 more than two                                  0
```
Thus over 99.81% of those unit residue pairs are excluded as candidates for two centers already by these modular tests (including pairs on which no center exists). Of the pairs admitting at least one modular squareclass, about 4.70% still admit two. These are counts of residue classes, **not** a percentage of the original problem solved or of actual centers. The analytic result in sections 1–4 supersedes the finite catalogue for centers divisible by 5 and eliminates even the remaining residue classes and primes nonunit at the test moduli.

## 6. Verification and remaining scope

`python3 complete_endpoint_squareclass_catalogue/check.py` reproduces the complete weighted catalogue, direct cycle-product checks for each type representative, uncompressed comparisons at small moduli, independent 2-adic enumeration, CRT arithmetic, and the finite exceptional modular calculations.

Lean checks modular power and parity arithmetic, the odd-divisor-of-a-two-power implication, the primitive-order uniqueness consequences, the finite terminal congruences, and the orientation case split with its branch premises explicit. The original Bang–Zsigmondy and Ljunggren results, and the full manuscript deductions from them, are **not** re-formalized in Lean. The arguments above invoke the classical theorems with their exact exceptional cases and signed-base hypotheses, not a computational conjecture.

This closes all ordered endpoint pairs {2,A},{2,B} when 5 is in the center, and further patterns with a common central prime q≡5 mod 8 when A≠3. It does not cover general rank-six configurations with a different endpoint pattern or arbitrary central support. Priority relative to the existing #850 literature and specialist human review are still pending. A next goal is to discharge the remaining A=3 situation for other q≡5 mod 8, investigate central supports with no such prime, and exploit the same primitive-divisor orientation mechanism when one endpoint contains more than one odd prime.
