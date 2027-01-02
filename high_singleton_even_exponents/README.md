# High-high singleton: exclusion of two even exponents on the right

Continuation of [PR280](../singleton_orientation_square_descent/README.md). We study two odd matching centers with exactly two prime factors at the center, one endpoint supported on {2,C}, and the other on {2,A,B}. The five odd primes A,B,C,D,E are distinct. The singleton endpoint is high (2-adic valuation >=2) in both centers. This is the remaining same-orientation part isolated in PR280. We close the entire **right-singleton subcase with both C-exponents even**, and obtain additional necessary conditions for all squareclass-two changes. This is an unbounded partial result, not a proof of all rank six.

## 1. Squareclass-two rigidity (either orientation)

Write the singleton endpoints 2^f C^c and 2^f' C^c', f,f'>=2. Put X=2^(f−1) C^c, Y=2^(f'−1) C^c'. For a right singleton the other half-endpoints and centers are X−1,Y−1 and 2X−1,2Y−1. For a left singleton they are X+1,Y+1 and 2X+1,2Y+1.

Suppose f,f' have opposite parity and c,c' have the same parity. The ratio of singleton endpoints has squareclass 2. At every odd prime p in {A,B,D,E}, the ratio is a unit congruent to 1 (the two endpoints are each congruent to the same difference of positions modulo p). Hence (2/p)=1, and all four primes are 1 or 7 modulo 8. This immediately implies:

1. C=3, since one of every three consecutive integers is divisible by 3, and 2 is a quadratic nonresidue at 3. No other support prime can be 3.
2. Neither 5 nor any prime q=3 or 5 modulo 8 other than C can divide the common gap: if such a prime divides it and is a unit at the singleton endpoints, the same ratio congruence would imply (2/q)=1. In particular 5 is absent from both supports and gap.
3. f,f'>=4. Indeed the center and the other odd half-endpoint are products of primes 1 or 7 mod 8, hence must each be 1 or 7 mod 8. For f=2 the center is 3 (right) or 5 (left) mod 8. For f=3 the other half-endpoint is 3 (right) or 5 (left). Both cases are impossible.

Thus if c,c' are odd, the remaining squareclass-two branch is necessarily C=3 with both high valuations >=4. For this odd-exponent branch the same support congruences, now using the C factor, give (3/p)=1 at p in {A,B,D,E} in the right orientation, and (3/p)=(-1/p) in the left orientation. Together with (2/p)=1 this puts all four primes in {1,23} mod 24 on the right, and {1,7} mod 24 on the left. These conditions do not themselves exclude that branch.

## 2. Right singleton: both C-exponents even are impossible

Suppose c,c' are even.

If f,f' are both even, the two right endpoints are squares, already impossible by the square-right theorem in PR280 for a center supported on two primes. If f,f' are both odd, then X,Y are squares. Apply that same theorem to the *auxiliary centers* X−1,Y−1 (the original opposite odd half-endpoints), whose supports are both {A,B}. Their right endpoints are X,Y, which are squares and share support {2,C}. This too is impossible.

It remains only the mixed case: after naming the centers suitably, singleton **half** X is a square W² and singleton **full** 2Y is a square V². From section 1 C=3. Thus
```
 W=2^u 3^b,  V=2^v 3^d,   u,v,b,d>0,
 U=W²−1=A^a B^k,        N=2W²−1=D^r E^s,
 U'=V²/2−1=A^a' B^k',   M=V²−1=D^r' E^s'.
```
All four odd primes are QR for 2. Each of W²−1 and V²−1 factors into two coprime odd integers, hence their roots' neighbors are pure prime powers. Swap names A,B and D,E separately to arrange
```
 W−1=A^a, W+1=B^k,    V−1=D^r', V+1=E^s'.
```
The four factors are 1 or 7 modulo 8. An even root with both neighbors in {1,7} mod 8 is 0 mod 8, so W,V are divisible by 8. In particular W,V>=24.

### 2.1. Both lower neighbors are primes

From W≡0 mod 8, W−1=7 mod 8, forcing A=7 mod8 and a odd. If a>1, Bang–Zsigmondy at exponent 2a for A^(2a)−1 gives a primitive odd prime of order 2a in A^a+1=W. It must be 3, since W is supported on {2,3}. But ord_3(A) divides 2, contradiction. Thus a=1. The same argument gives r'=1, i.e.
```
 A=W−1, D=V−1 are actual primes.
```
The classical primitive-divisor theorem is used exactly as in PR279 (original paper [Zsigmondy, 1892](https://zenodo.org/records/2131326), modern statement [Theorem 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/00CB15A420148CB9BE84C79DA82DEB03/S0308210520000062a.pdf#page=4)). Both possible exceptions to the theorem are absent for the odd base A and exponent 2a>2.

### 2.2. Both upper neighbors are primes as well

If k>2, the primitive divisor of B^k−1=W must be 3, again impossible since ord_3(B)<=2. Thus k=1 or2; likewise s'=1 or2.

Suppose k=2, so W=B²−1 is supported exactly on 2 and3. The odd prime 3 divides only one of B−1,B+1, so the other is a power of 2. Since W has positive 3-valuation, B≠3. Consequently the possibilities are
```
 B−1=2^j, B+1=2*3^b   or   B+1=2^j, B−1=2*3^b
```
with j>=2. The first gives 2^(j−1)+1=3^b. Applying Bang–Zsigmondy to 2^(2(j−1))−1, the only possible exponent j−1 is 1 or 3 (the latter is the Zsigmondy exception). Thus B=5 or17. The second gives 2^(j−1)−1=3^b; primitive order 2 modulo3 forces j−1=2, with the possible exceptional j−1=6 ruled out by 63=3²*7. Thus B=7. The complete possibilities for W=B²−1 are 24,288,48.

The same applies to V if s'=2. These possibilities are all eliminated:
- 288 is impossible for either root since 287=7*41 is not prime, contrary to section 2.1.
- 24 introduces the prime 5 into W²−1 or V²−1, impossible by section 1.
- If W=48, N=2W²−1=4607=17*271. Since V−1 is prime and M=V²−1 has the same two-prime support, V−1 must be 17 or271. V=18 is not divisible by8, and V=272=16*17 is not supported on {2,3}.
- If V=48, U'=V²/2−1=1151 is prime, whereas U' must have the two odd primes A,B.

Hence k=s'=1. Both W−1,W+1 and V−1,V+1 are now pairs of primes.

### 2.3. Final size contradiction

Because U=(W−1)(W+1)=AB and M=(V−1)(V+1)=DE, and the other center and half-endpoint have these same positive supports,
```
 2W²−1=N >= DE=V²−1,
 V²/2−1=U' >= AB=W²−1.
```
The first forces V²<=2W², the second V²>=2W². Equality is impossible for positive integers (the 2-adic valuations have opposite parity). This closes the mixed case.

Combining the three parity cases, a right high-high singleton match of rank-six shape must have **at least one of c,c' odd**. No height limit, multiplier restriction beyond high-high itself, or restriction on the variable prime C was used.

## 3. A general cross-Legendre obstruction in right squareclass-two changes

This also applies when c,c' are odd, without a square root assumption. By section 1, all A,B,D,E are 1 or7 mod8, and f,f'>=4. Therefore in the right orientation U,N,U',M are all 7 mod8. Their absolute parity masks u,u' at A,B and w,w' at D,E are all nonzero.

Use bits for Legendre signs (0 for residue). Let K be the 2-by-2 matrix whose rows are A,B and columns D,E, with entries `chi_p(q)`. At A,B the centers are 1 modulo those primes, so K w=K w'=0. At D,E the odd half-endpoints equal -1/2, whose character is that of −1 because 2 is a residue. Reciprocity gives K^T u=K^T u'=0: the sign correction is exactly the required (-1/p) because U and U' are 3 mod4. More explicitly if α,δ are the mod-4 sign bit vectors of A,B and D,E, then the opposite-leg symbol matrix is K^T+δ α^T, and α^T u=α^T u'=1.

If K is nonzero, its rank is 1 (both kernels contain nonzero vectors). The two absolute masks in each kernel would coincide, as a one-dimensional binary space has a unique nonzero vector. This would give square ratios on both the central and multiple endpoint positions, forbidden by the established Størmer pair-squareclass separation (see [PAIRWISE_SUPPORT_RANK.md](../PAIRWISE_SUPPORT_RANK.md)). Consequently **K=0: every central support prime is a quadratic residue at each of the two odd primes on the multiple endpoint**. The reciprocal characters follow the known sign corrections. This new necessary condition applies to the remaining right squareclass-two branch C=3, c,c' odd, not just to the closed even-exponent branch.

## 4. Left singleton mixed-even branch: sharp necessary conditions

If c,c' are even and f,f' have opposite parity in the left orientation, again C=3. With the root naming as above,
```
 U=W²+1, N=2W²+1, U'=V²/2+1, M=V²+1.
```
The prime supports of W²+1 and V²+1 force A,B,D,E=1 mod4. Section 1 gave 2-residuosity, so they are all 1 mod8.

Neither U nor M is itself a square (between W² and (W+1)², or analogous V). Nor can N or U' be squares. If z²=2Z²+1 with Z supported on 2,3 and both primes present, the two coprime halves (z−1)/2 and (z+1)/2 must be 2^(2u−1) and 3^(2b), in some order, where Z=2^u3^b. The odd half cannot be 1 (Z>=6), so it contains all odd factors. Their difference is 1. For u=1, 2−3^(2b) cannot equal 1; for u>=2 that equality is impossible modulo8. Hence 3^(2b)−1=2^(2u−1). Factor (3^b−1)(3^b+1): both factors are powers of 2 differing by 2, so they are 2 and4. Thus b=1,u=2,Z=12 and z²=289=17². In N or U' this contradicts the required two-prime odd support. For U' take Z=V/2, which still contains 2 and3 since f>=4 and V is even with 2-adic valuation at least2.

All four absolute parity masks are therefore nonzero. The same cross matrix calculation (now no reciprocity sign corrections: all primes 1 mod4) forces K=0. Furthermore U,U',N,M are all 1 mod3. If at least one of A,B is 2 mod3, its Legendre parity row at 3 is nonzero, forcing the two nonsquare absolute masks at A,B to coincide. Similarly for D,E. Both pairs cannot have this property, by the pairwise Størmer criterion. Hence at least one of the pairs {A,B}, {D,E} consists entirely of primes 1 mod24.

This is a necessary condition, not a closure of the left mixed-even branch.

## 5. Verification and scope

The Python checker verifies the exact exceptional arithmetic, the modular residue implications and all finite 2-by-2 cross-kernel configurations; the endpoint factor scan to 2,000,000 is a regression only. Lean verifies the finite mod8 logic, the exceptional prime factors, the size sandwich, the cross-kernel obstruction, and mod5 and elementary terminal arithmetic. Bang–Zsigmondy, the earlier square-descent proof (and its published Scott–Styer input), Størmer's separation and the full manuscript deductions are not re-proved in Lean. No unbounded computational search or analytic height premise is used.

The right high-high pattern with two even C-exponents has now been completely excluded. The nonsquare right patterns with at least one odd C-exponent and the corresponding left singleton cases remain open. The next objective is to couple the exact cross-Legendre matrix restriction to higher-order congruences, especially the residual C=3 odd-exponent squareclass-two branch.
