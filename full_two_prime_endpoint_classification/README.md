# Full classification of equal two-prime endpoints

**Partial result for Erdős #850, superseding PR278's central-prime restrictions.** For odd positive centers whose two endpoints each have prime support consisting of 2 and a single odd prime, this gives a complete, unbounded classification of every repeated ordered endpoint support. The middle term is not otherwise restricted. The proof uses classical Bang–Zsigmondy and Ljunggren's square-repunit theorem. It does not solve all rank six or the general Erdős problem; human review and priority assessment are pending.

## 1. Statement

Let A,B be distinct odd primes and N>1 satisfy
```
 N-1=2^a A^b,     N+1=2^f B^g,     a,b,f,g>0.
```
The only fixed ordered pairs (A,B) for which more than one such center exists, and their complete sets of centers, are
```
 (A,B)      centers
 (3,5)      19,49
 (3,7)      13,55,97
 (5,3)      11,161
 (11,3)     23,485
```
Any two distinct centers in each row are coprime. Thus **no** two centers in this entire endpoint-support pattern can have the same prime support at the middle term, since both middle terms exceed 1 and equal support would imply a common prime.

In particular the rank-six pattern with 2 shared by the two endpoints, exactly two primes at each endpoint and three at the center is completely excluded. The same proof excludes this endpoint pattern at other ranks. It has no assumption on a central prime, parity of the multiplier, size of any exponent, or any residue class of A or B.

The following proof is analytic. The finite interval scan is only a regression and is not used for completeness.

## 2. Orientations and primitive orders

Because the two endpoints are even and differ by 2, exactly one of a,f equals 1. Write the two possible orientations independently:
```
 L=2 A^b+1,          A^b+1=2^u B^h,
 R=2 B^g-1,          B^g-1=2^v A^k,
 u,h,v,k >= 1.
```
Bang–Zsigmondy ([original paper, 1892](https://zenodo.org/records/2131326), modern statement [Theorem 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/00CB15A420148CB9BE84C79DA82DEB03/S0308210520000062a.pdf#page=4)) ensures a primitive prime divisor of x^n-1 for x>1,n>1 except n=2 when x+1 is a power of 2, and x=2,n=6. Such a divisor has multiplicative order n for x modulo the divisor.

**Left orientation.** If b=1, B|A+1 and B is odd, so ord_B(A)=2. For b>1 apply the theorem at (x,n)=(A,2b); A is odd and 2b>2. The primitive prime divides A^b+1, is not 2, and is therefore B. In every case
```
 ord_B(A)=2b.
```
Consequently there is at most one L for each fixed A,B.

**Right orientation.** If g=1, ord_A(B)=1. If g>1 and not the exceptional case g=2 with B+1 a power of 2, the primitive prime divisor of B^g-1 must be A, hence ord_A(B)=g. (The exception x=2,n=6 is irrelevant.) If the divisor is primitive, it cannot divide B-1, so for g>1 the integer B-1 is a power of 2. Thus two different right-oriented centers require exactly the exception g=2 and a second exponent g=1.

### The nonprimitive exception g=2

If B+1=2^t, then B=2^t-1 is prime, with t>=2. B=3 gives B²−1=8, without an odd prime A, impossible. Otherwise t is odd: an even t>=4 would factor B. Since B²−1 has only odd prime A, the odd part of B−1=2(2^(t−1)−1) is a power of A. Factor it as
```
 2^(t−1)−1 = (2^((t−1)/2)−1)(2^((t−1)/2)+1).
```
The two factors are odd and coprime, and if t>=5 both exceed 1. So t=3, B=7,A=3. The two right-oriented centers are R=13 and R=97, and ord_7(3)=6 permits the accompanying left center only at b=3, L=55. All three are realized. This also accounts for every possible right-right collision: outside the exceptional case the primitive order determines g uniquely.

It remains only to classify simultaneous left and right orientations, with the right one either g=1 or g>1 primitive.

## 3. Opposite orientations, g=1

The right equation is
```
 B-1=2^v A^k.
```
Thus B=1 mod A. If b is even, A is odd and A^b+1=2 mod 8, so u=1, and the left equation modulo A would read 1=2, impossible. Hence b is odd. If b=1 then A+1>=2B and B−1>=2A, also impossible. Therefore b>1 odd.

The primitive order 2b=ord_B(A) divides B−1=2^v A^k, so b is a positive power A^j, j>=1. Since B is primitive at exponent 2b, B does not divide A+1. As b is odd and A+1 divides A^b+1, this forces A+1 to be a power of 2. If j>=2, then A^A+1 divides A^b+1 (the exponent quotient is odd), and (A^A+1)/(A+1) is an odd integer >1. Its only possible prime divisor is B. But then B divides A^A+1, contradicting ord_B(A)=2b>2A. Thus **b=A**.

For A=3, 3³+1=28=4*7 gives B=7 and L=55,R=13 already listed.

For A>3, write A=2^t−1, t odd>=3 (primality rules out even t>=4), in particular A>=7 and A=3 mod 4. The quotient
```
 S = (A^A+1)/(A+1)
   = A^(A−1)−A^(A−2)+...−A+1
   = B^h
```
is odd (there are A odd terms). We now obtain a contradiction by elementary congruences and size alone.

* Modulo A², S=1−A. Since B=1+2^v A^k, k>=2 would make B^h=1 modulo A², contradiction. Thus k=1.
* Modulo 4, every term of the alternating sum is 1, so S=A=3 mod 4. Therefore B=3 mod 4 (and h is odd); B−1=2^v A gives v=1. Hence B=2A+1.
* The binomial expansion modulo A² gives B^h=1+2Ah. Comparing with 1−A implies A divides 2h+1.
* S<A^(A−1), since A^A+1<A^A+A^(A−1). Because B>A, h<A−1. The positive integer 2h+1, strictly below 2A−1, is a multiple of A. It must equal A, so 2h=A−1.
* Finally 2A+1<(A−1)² for A>=7. On the other hand
```
 S = A^(A−2)(A−1) + (A^(A−2)+1)/(A+1)
   > A^(A−2)(A−1).
```
But B^h <= (A−1)^(2h) = (A−1)^(A−1) <= A^(A−2)(A−1), contradiction.

This completely excludes the larger Mersenne case, without Ljunggren or any assumption on a central prime. The inequality and the square-zero-ring expansions are checked in Lean.

## 4. Opposite orientations, g>1 primitive

Now ord_A(B)=g, hence B−1 is a power of 2 as established in section 2. There are exactly three subcases.

### 4.1. g>1 odd

The quotient (B^g−1)/(B−1) is odd, so the exact right equation implies this quotient equals A^k. It is also 1 modulo B. Since ord_B(A)=2b, we have 2b|k; in particular k is even. This is the square-repunit equation
```
 (B^g−1)/(B−1) = (A^(k/2))².
```
Ljunggren's [1943 theorem, original paper](https://msleziak.com/temp/Ljunggren.pdf#page=1), or the statement in [Broughan and Zhou, Integers 12 (2012), Lemma 4](https://math.colgate.edu/~integers/m34/m34.pdf#page=4), says that for integer |x|>1 and n>2 the only possibilities for (x^n−1)/(x−1)=y² with y>0 are (x,n,y)=(7,4,20),(3,5,11).

Since g is odd, B=3,g=5,A^(k/2)=11. Thus A=11,k=2. The left order ord_3(11)=2 gives b=1. The exact pair is L=23,R=485.

### 4.2. g>2 even

B²−1 divides B^g−1. If it had an odd prime divisor, it would be A, contradicting ord_A(B)=g>2. Thus B²−1 is a power of 2. Both B−1 and B+1 are powers of 2 differing by 2, so B=3.

If g has an odd divisor d>1 then d<g, 3^d−1 divides 3^g−1, and 3^d−1 has 2-adic valuation 1 and is >2. Its odd prime divisor contradicts primitive order g. Thus g is a power of 2. If g>4, then 3^4−1=80 divides 3^g−1 and its odd prime 5 contradicts primitiveness. Hence g=4 and A=5 from 3^4−1=80. The left order ord_3(5)=2 gives b=1, and L=11,R=161.

### 4.3. g=2 primitive

Write B−1=2^t, so B=2^t+1 is prime. Then t is a power of 2: otherwise t=2^s*d with d>1 odd gives a nontrivial factorization of (2^(2^s))^d+1. B=3 is impossible as B²−1=8 has no odd prime A; therefore t>=2 is even.

The odd part of B+1 is 2^(t−1)+1, since t>=2. It must equal A^k. As t−1 is odd, 3 divides this odd part; consequently A=3. If t>=8, apply Bang–Zsigmondy to 2^(2(t−1))−1, with exponent >6. Its primitive prime divisor lies in 2^(t−1)+1 and cannot be 3 (which already has order 2 for base 2). Contradiction. Thus t=2 or4.

For t=2, B=5. The left order ord_5(3)=4 forces b=2, and 3²+1=2*5. Hence L=19,R=49. For t=4, B=17; ord_17(3)=16 yields b=8. But 3^8+1=2*17*193, not of the required form 2^u*17^h. This candidate is impossible.

Sections 2–4 exhaust every possible repeated endpoint support: two left orientations are impossible, all repeated right orientations were classified, and all opposite orientations are covered. No additional exponents or prime sizes are left open in this support pattern.

## 4a. Degenerate endpoints supported only on 2

The same conclusion includes **at most** two prime support primes at each even endpoint. If both endpoints are powers of 2, the only possibility is N=3.

If only the left endpoint is a power of 2, then N−1=2^a, N+1=2^f B^g with B odd prime. The case a=1 gives N=3 and no odd prime at the right endpoint, so a>=2, f=1. Hence
```
 2^(a−1)+1=B^g.
```
Writing s=a−1, for s=1 the odd prime is 3 with order 2, and for s=3 the value is 9, again with B=3. For s>1, s≠3, apply Bang–Zsigmondy to 2^(2s)−1; its primitive odd prime divisor lies in 2^s+1, so ord_B(2)=2s. Thus a repeated B can occur only for s=1,3 with B=3, giving centers N=5,17. They are coprime.

If only the right endpoint is a power of 2, write N−1=2^a A^b and N+1=2^f. Here f>=2 and a=1, so A^b+1=2^(f−1). An even b would give A^b+1=2 mod 8 but A^b+1>2. An odd b>1 gives A+1 times an odd factor >1, also impossible. Thus b=1, which fixes N=2A+1 uniquely for each A.

This proves that **every odd center with at most two prime factors at each endpoint** is excluded as a candidate for a three-support collision. No condition on the prime factors of the center is needed.

## 5. Exact table, central supports, verification

The factorizations of all nine centers with exactly two primes on both endpoints are:
```
 N     N−1         N+1
 19    2*3²        2²*5
 49    2⁴*3        2*5²
 13    2²*3        2*7
 55    2*3³        2³*7
 97    2⁵*3        2*7²
 11    2*5         2²*3
 161   2⁵*5        2*3⁴
 23    2*11        2³*3
 485   2²*11²      2*3⁵
```
There are six pairs of distinct centers in the four rows of section 1, plus the single degenerate pair (5,17) when the left endpoint is a power of 2. Direct integer gcd calculations give 1 in every case. Hence these are **not** collisions of the three ordered supports.

The Python program independently verifies all factorizations, primality, relevant multiplicative orders, the exceptional prime cases and gcds. A factor-sieve comparison up to two million centers is an independent regression; a separate JavaScript scan to ten million also found exactly the four groups. Neither scan is used as a proof of completeness.

Lean checks the square-zero arithmetic of the large-prime branch, the forced half exponent and the nonasymptotic lower/upper size contradiction, concrete orders and factorizations, the pairwise gcd table, and the implication eliminating a common center prime once the analytic classification is established. The two classical external theorems and all infinite reductions using them are not re-proved in Lean. No claim of a fully kernel-formalized solution is made.

This proof supersedes the earlier requirement that 5 divide the center or that some central prime be 5 modulo 8: the **entire** two-prime endpoint pattern is closed. In the rank-six investigation, the other support patterns (including a three-prime endpoint, or odd endpoints with 2 in the central support) remain to be handled.
