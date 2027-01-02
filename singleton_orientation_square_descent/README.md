# Primitive-order orientation reductions and square-endpoint descent

Follow-up to [PR279](../full_two_prime_endpoint_classification/README.md). We study the next odd-center rank-six support pattern: one even endpoint has one odd prime and the other has two, while the center has two distinct primes. The results below give new unbounded exclusions and necessary conditions; they do not close every configuration in this rank-six case.

## 1. Notation and orientations

For an odd center N, the even endpoints differ by 2, so exactly one has 2-adic valuation 1. Call the endpoint with a single odd prime C the singleton endpoint, and the other the multiple-prime endpoint. In the case being studied the latter's two odd primes are A,B. The singleton endpoint has the form 2^f C^c. We call it low if f=1 and high if f>=2.

The four endpoint equations, after dividing the other even endpoint by the common factor 2, are:
```
 singleton right, low:   C^c - 1 = 2^u A^a B^b
 singleton left, low:    C^c + 1 = 2^u A^a B^b
 singleton right, high:  2^(f-1) C^c - 1 = A^a B^b
 singleton left, high:   2^(f-1) C^c + 1 = A^a B^b
```
All odd exponents are positive, u>=1 and f>=2 where applicable. These are exact endpoint equations, independent of the prime support of the center.

## 2. Complete elimination of the low-low singleton orientation

In fact the following holds for any number of odd primes at the other endpoint.

* **Singleton left**: if both centers are low with the same C, compare exponents c<d. Bang–Zsigmondy applied to C^(2d)-1 supplies an odd prime of order 2d in C^d+1 (C odd, d>1, hence neither exception occurs). Such a prime cannot occur in C^c+1. Therefore the other endpoints cannot share their prime support.
* **Singleton right**: compare c<d in C^c-1 and C^d-1. Bang–Zsigmondy at exponent d gives a primitive odd prime of order d absent from C^c-1, except if d=2 and C+1 is a power of 2. Then c=1 and the possible centers are 2C-1 and 2C²-1. Their gcd is 1, since (2C-1)(2C+1)−2(2C²-1)=1. Consequently their central supports cannot agree.

We use the exact primitive-divisor exceptions as in [Bang–Zsigmondy, 1892](https://zenodo.org/records/2131326), modern statement [Theorem 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/00CB15A420148CB9BE84C79DA82DEB03/S0308210520000062a.pdf#page=4). The conclusion uses no center-rank or size hypothesis. In a hypothetical match with singleton endpoint, the singleton cannot be low at both centers.

As a consequence, if the common displacement has 2-adic valuation at least 2, then the two centers have the same low endpoint (they agree modulo 4); the singleton must therefore be **high at both**. If the displacement has valuation exactly 1, the orientations are opposite and the singleton is low at one center only. This isolates the even-multiplier branch without a condition on odd external prime counts.

## 3. Primitive-divisor budgets for the singleton exponent

Write τ(n) for the number of positive divisors and n_odd for the odd part. With two odd support primes A,B, every distinct primitive order must be assigned to a distinct prime of {A,B}. This provides exact necessary restrictions on the low singleton exponent without enumerating its size.

### Low right (minus)

Each divisor d>1 of c supplies a distinct primitive odd prime of order d in C^c−1, except possibly d=2 when C+1 is a power of 2. If C−1 is not a power of 2, at least one additional odd prime of order 1 occurs. Hence
```
 τ(c)−1−[2|c and C+1 is a power of 2]+[C−1 is not a power of 2] <= 2.
```
For example:
- If neither C±1 is a power of two, c=1 or c is prime.
- If C−1 is a power of two and C+1 is not, c=1, a prime, or the square of a prime.
- If C+1 is a power of two and C−1 is not, c=1, a prime, or 4.
- For C=3 (the only prime with both neighbors powers of two), c can only be 1, p, p², 8, or 2p for an odd prime p in the last case.

### Low left (plus)

For each divisor d of c with c/d odd, apply Bang–Zsigmondy to C^(2d)−1; its primitive odd prime lies in C^d+1, and thus in C^c+1. Distinct d induce distinct orders 2d. The only possible lack of a primitive prime is d=1 and C+1 a power of 2. Therefore
```
 τ(c_odd)−[c odd and C+1 is a power of 2] <= 2.
```
An even c has odd part 1 or prime; an odd c is 1 or prime except when C+1 is a power of 2, in which case c may additionally be a prime square. These are necessary shapes, not an assertion that all are realizable.

### High singleton, either side

Let D=gcd(f−1,c) and W=2^((f−1)/D) C^(c/D). Then W is an even integer >=6 and the odd multiple-endpoint part is W^D±1. The squarefree-support budget can be sharpened here: there are no primitive-divisor exceptions for W, and the order-1 factor W−1 is odd and >1.

- High right: each divisor of D (including 1) requires a different odd prime; D=1 or a prime.
- High left: the divisors with D/d odd require different odd primes; D=2^j or 2^j p with p an odd prime.

If two centers both have high singleton endpoints, then the **shifted determinant**
```
 (f−1)c'−(f'−1)c
```
must be nonzero. Otherwise these two positive integer pairs are proportional, and the two singleton halves are different positive powers of the same W>=6. Their opposite odd parts W^D±1, W^D'±1 have a primitive prime at the larger exponent (order D' for minus, 2D' for plus) which cannot occur at the smaller. This contradicts equal support. This determinant is not the ordinary exponent determinant fc'−f'c, and its nonvanishing does not depend on the previously established full-rank theorem.

## 4. Square right endpoint: a complete new exclusion

We prove a stronger statement than required for the specified rank-six pattern:

**Theorem.** Two distinct odd centers with the same support at the middle term, containing at most two distinct primes, and the same support at the right endpoint cannot both have square right endpoints. There is no restriction on the left endpoint support or on the number of distinct primes at the right endpoint.

Write N+1=W² and M+1=V², W,V positive even. The middle term N=W²−1=(W−1)(W+1). The two factors are odd and coprime. If W=2 then N=3; any larger even V has two nontrivial coprime factors V±1, contradicting one-prime central support. Hence W,V>=4 and the central support must consist of exactly two odd primes D,E, with both factors pure powers. Also W and V share the same prime support because their squares do; in particular 2 divides both.

If these two roots have the same ordered assignment of D,E, then they give two positive solutions of
```
 E^e - D^d = 2
```
(or swapped naming). [Scott and Styer, *On p^x−q^y=c and related three term exponential Diophantine equations with prime bases*, Theorem 6](https://homepage.villanova.edu/robert.styer/ReeseScott/2004JNTPaper/reesepapJNTversionpostreferee26April2011.pdf#page=14), J. Number Theory 105 (2004), DOI [10.1016/j.jnt.2003.11.008](https://doi.org/10.1016/j.jnt.2003.11.008), gives uniqueness for p^x−q^y=2^h for distinct positive primes and positive exponents, with the sole exception p=3,q=2,h=0. Here h=1 and both bases odd. Thus W=V, contrary to a distinct center.

It remains to exclude **swapped assignments**:
```
 W−1=D^d, W+1=E^e,
 V−1=E^e', V+1=D^d'.
```
If W,V have an odd common support prime C, then E^e=1 mod C and E^e'=−1 mod C, so ord_C(E) is even and divides e. Likewise ord_C(D) is even and divides d'. Thus both upper exponents e,d' are even, and W+1,V+1 are odd squares. Consequently W,V are 0 mod 8. Their lower factors are 7 mod 8, forcing D=E=7 mod 8 and d,e' odd.

If there is no odd support prime, both W,V are powers of 2 and W,V>=4. Thus W,V are 0 mod 4. Both lower factors are 3 mod4, forcing D,E=3 mod4 and d,e' odd, while the upper factors have residue 1 mod4 and e,d' even. Because E^e=2 mod D and D^d'=2 mod E, these two squares imply 2 is a quadratic residue at each of D,E. Combining with D,E=3 mod4 again gives D,E=7 mod8.

In both cases D^d=W−1=−2 mod E and E^e'=V−1=−2 mod D. Since d,e' are odd, the supplementary laws give
```
 (D/E)=(-2/E)=-1,    (E/D)=(-2/D)=-1.
```
But D,E both 3 mod 4, so quadratic reciprocity requires (D/E)(E/D)=−1, a contradiction. This proves the theorem.

In the rank-six singleton-right pattern, this rules out **every pair in which the two right singleton endpoints are both squares**, including every high-high pair with f,c,f',c' even, independently of the size and of the external gap primes. It also shows why the assignment swap in a square-root descent cannot just be ignored.

### Even centers with at most two support primes

The same square-right theorem in fact holds for **both parities of the center**. For N even the square root W of N+1 is odd; N=W²−1 has at most two prime factors, including 2. Because gcd(W−1,W+1)=2, the possible odd prime of the middle term can divide only one factor. The other factor is a power of 2. Thus W=2^m+1 or W=2^m−1 for some m>=1. If N has only the prime 2, both factors are powers of 2 and W=3.

We claim that two distinct odd integers W,V>1 of the form 2^m±1 with the same prime support can only be 3 and 9:
- For two plus signs, apply Bang–Zsigmondy at exponent twice the larger m. The primitive prime divides the larger plus value and is absent from the smaller. The only possible exception is m=3, giving 9; the smaller plus values are 3 and 5, so only 3 has the same support.
- For two minus signs, the primitive prime divisor at the larger exponent n is absent from the smaller, except n=6. The exceptional value 63 has support {3,7}, not shared by any of the smaller values 3,7,15,31.
- For opposite signs, let W=2^m+1 and V=2^n−1. Outside m=3 and n=6, the two primitive orders force 2m|n and n|2m, hence n=2m. Then V=W(2^m−1); equality of supports and gcd(W,2^m−1)=1 force 2^m−1=1, giving W=V=3. If m=3, W=9, and the only minus value with support {3} is 3 (by the same minus primitive-order argument, directly checking 63). If n=6, V=63 includes 7, and 7 cannot divide any plus value because ord_7(2)=3 is odd. This exhausts the exceptions.

The possible distinct roots 3 and 9 give centers 8 and 80, whose prime supports are {2} and {2,5}, not equal. Hence no match with even centers and at most two central primes can have both right endpoints square either. This extends the theorem to any parity, and covers the square-right subcase of the even-center rank-six orientation as well.

## 5. Verification and limits

The independent Python program verifies the finite primitive-order budgets against exact factorizations at test bases/exponents (not as a proof of the unbounded theorem), checks the square-swap terminal residues and reciprocity, and scans odd centers through 2,000,000 for the target 3-prime/2-prime endpoint pattern. The sample has 122,193 ordered support triples at the endpoints and nine repeated pairs; all the centers of these pairs are coprime, with both high-high and opposite orientations represented. An endpoint scan is not used as a proof of global exclusion. A separate square-right scan checks distinct combined right/center support pairs at the same height, now for both parities.

Lean formalizes the cardinality argument for distinct primitive orders, the coprime exceptional centers, the even-order implication from an order dividing a doubled exponent but not the exponent, the mod-8 lower/upper square descent, terminal reciprocity contradiction, and the shifted determinant identity. Bang–Zsigmondy, the published Scott–Styer uniqueness theorem, and quadratic reciprocity are external classical inputs; the full structural proof is in this manuscript, not completely kernel-formalized.

The open region includes high-high singleton pairs with at least one nonsquare right endpoint, high-high left singleton configurations, and opposite orientations not excluded by earlier cases. In particular it would be incorrect to infer closure of the entire 3-prime/2-prime rank-six pattern from the new exponent shapes. The next target is to use the exact divisor budgets and shifted determinants to exclude non-square high-high pairs (and, in the opposite-orientation branch, to exploit the two central prime support constraints jointly).
