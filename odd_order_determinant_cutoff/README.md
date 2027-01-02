# Odd-order rigidity, determinant lifting and a finite monotone branch

Continuation of [PR281](../high_singleton_even_exponents/README.md). Work in its surviving right-singleton high-high squareclass-two case with both exponents of the singleton odd prime odd. We derive complete 2-primary rigidity (not merely quadratic residuosity), an explicit overlap bound using linear forms in logarithms, and reduce the coordinatewise comparable subcase to an exact finite list. The comparable case is then completely excluded by the certified finite sieve; the arbitrary non-comparable case remains open.

## 1. Notation and full odd-order rigidity

Put
```
 X=2^u3^c < Y=2^v3^d,       u,v>=3, c,d positive odd, u≠v mod 2,
 U=X−1=A^a B^b,             U'=Y−1=A^a' B^b',
 N=2X−1=D^r E^s,            M=2Y−1=D^r' E^s'.
```
These are the two odd half-endpoints and two centers; the singleton right endpoints are 2X and 2Y. The five odd support primes are distinct. By PR281, A,B,D,E are each congruent to 1 or 23 modulo 24, 5 is absent from the supports and the gap, and the cross-Legendre matrix is zero.

The **shifted determinant** `u*d-v*c` is odd, as is the ordinary determinant `(u+1)*d-(v+1)*c`. For p in {A,B},
```
 2^u3^c=2^v3^d=1 mod p.
```
Eliminating each base gives 2^(u*d-v*c)=3^(u*d-v*c)=1 mod p. For p in {D,E}, the identical calculation uses the ordinary determinant. Consequently
```
 ord_p(2) and ord_p(3) are both ODD for all p∈{A,B,D,E}.
```
This is strictly stronger than both bases being quadratic residues. If p has 2-adic valuation h in p−1, both bases are in the full 2^h-th-power subgroup, even for arbitrarily large h. Because p is odd, the same odd-order property lifts to every power of p (the kernel of reduction modulo p has odd prime-power order). In particular all primes of the four odd values obey a finite safe sieve that tests pow(2,oddpart(p−1),p)=pow(3,oddpart(p−1),p)=1.

## 2. Absolute multi-endpoint parities and lifted determinant

The two odd half-endpoints U,U' are both 23 modulo 24, so their two exponent parity vectors are nonzero. Moreover they have opposite quadratic character modulo 5. Indeed N and M are 2 or 3 modulo5, and their singleton endpoints have opposite quadratic character since their ratio has squareclass2. Consequently the two center residues are 2 and3, and the corresponding half-endpoint residues are 3 and1 respectively. This forces the two absolute parity vectors (a,b),(a',b') to be distinct. In two dimensions over F2, distinct nonzero vectors are independent. Hence
```
 Γ=a*b'−a'*b is ODD and nonzero.
```

Define m=min(u,v), n=min(c,d), G=gcd(X,Y)=2^m3^n, and s0=ν_3(|Γ|). Both U and U' equal −1 modulo G. The multiplicative identities in the unit group give
```
 A^Γ = U^b'/U'^b,
 B^Γ = U'^a/U^a'.
```
Write ε_A=1 if A=1 mod24 and −1 if A=23 mod24, and similarly for B. Because Γ is odd, the right-hand signs modulo G must equal ε_A and ε_B respectively (reduce modulo24). Thus the signed integers ε_A A and ε_B B raised to |Γ| are 1 modulo G.

The unit group modulo 2^m is a 2-group: raising to an odd exponent is invertible, giving A=ε_A and B=ε_B modulo 2^m. At 3^n, both signed values are 1 modulo3, and elementary LTE at 3 gives their valuations at least n−s0. Therefore
```
 L = 2^m * 3^max(1,n−s0),
 A=ε_A mod L,       B=ε_B mod L,
 A,B >= L−1.
```
In particular L−1 <= sqrt(X−1). These are **joint high-order congruences on both support primes**, not two independent Legendre symbol screens. They imply:
- The center with the smaller 2-exponent m cannot have a small 3-exponent: if it has exponent c_m, then 2^m*3^c_m−1 >= (3*2^m−1)^2, so c_m>=5 (since m>=3 and c_m is odd).
- If Γ is coprime to 3, then A,B are congruent to their signs modulo G itself. In the coordinatewise comparable situation X|Y, this is immediately impossible because A,B would each be at least X−1.

## 3. Effective overlap bound and comparable cutoff

Let T=log X and H=log Y. Apply the real-field version of Matveev's theorem as stated by [Bugeaud, Mignotte and Siksek, Annals of Mathematics 163 (2006), Theorem 9.4, printed p.989](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21) to
```
 Λ=2^v 3^d A^(−a') B^(−b')−1 = 1/(Y−1).
```
The form is nonzero, the bases are positive rational primes, field degree1, and all modified logarithmic heights can be their ordinary logs. The coefficient maximum is <2H since log2>1/2. For four logarithms the coefficient 1.4*30^7*4^4.5 is <10^14. Because A,B<X and log2*log3<1, the product of heights is <T². Hence
```
 log(Y−1) < 10^14*T²(1+log(2H)),
 H < 2*10^14*T²(1+log(2H)).
```
The second uses H−log(Y−1)<1 and T>1. A generous explicit self-cutoff is
```
 H < 10^17*T³.
```
For if H=10^17 T³ z, z>=1, then 1+log(2H)<42+3T+z<=46Tz and the right side is at most 2*10^14*46*T³z<10^17*T³z.

Since |Γ| <= (a+b)(a'+b') < 4*T*H, section 2 yields
```
 G <= 3^s0 L <= |Γ| (1+sqrt(X−1))
   < 8*10^17 T^4 sqrt(X).
```
This is an effective upper bound on the overlap of the two singleton halves, with no bound assumed on the exponents at the larger center.

If X divides Y, then G=X, so exp(T/2)<8*10^17*T^4. This is impossible for T>=128: at 128, the integer comparison 8^64 > 8*10^17*128^4*3^64 proves the strict reverse inequality using e>8/3, and the ratio exp(T/2)/T^4 increases for T>=128 (by log z<=z−1 or differentiation). Thus
```
 X|Y  =>  log X<128,  X<2^192
```
using log2>2/3. More generally the mass lost in the smaller singleton half satisfies
```
 log(X/G) > T/2−42−4 log T.
```
As X<Y, both component exponents cannot decrease. Hence for sufficiently large T a non-comparable survivor must decrease one of its two multiplicities by at least the displayed weighted amount. This cuts away the unbounded monotone-growth region, without abc or spectral assumptions.

## 4. Exact finite sieve for the comparable subcase

There are finitely many X=2^u3^c<2^192 with u>=3 and c positive odd. When X|Y, m=u,n=c. Use t=bit_length(X)>T; if L is a current lower modulus bound, then log(L−1) > floor(log_2 L)/2, because L=2^u3^k with k>=1. Therefore
```
 |Γ| < 4*10^17*t^4 / floor(log_2 L)^2.
```
Iterate this upper bound on 3^s0 and the resulting lifted modulus L. Retain candidates only when (L−1)^2 <= X−1 and X mod5 is 2 or 4 (N mod5=3 or2). This leaves 781 candidates by exact integer arithmetic.

For each prime p<=200,000, reject a candidate if p divides either U or N but fails the full odd-order test of §1. At a known divisor of U also require p=ε modulo L. Strip exact valuations; reject if a term has more than two distinct certified factors, has exactly two but a nontrivial leftover cofactor, or cannot have the required remaining factors by the lower bound. Independently implemented Python and JavaScript give 52 survivors before optional certified factoring. These are necessary candidates for the *smaller* center, not actual matches.

The optional PARI stage computes a factorization or partial factorization of each cofactor, accepts a prime only after `isprime` (not a probable-prime test), verifies the product, and rejects only by certified bad primes or certified support-count failures. A timeout or unresolved factor is retained, never treated as exclusion. Thus this stage is an additional finite sieve and does not replace the analytic cutoff. A fully factored smaller center surviving the necessary conditions would still require exclusion of its possible larger partner. In the actual certified run, however, **none survives**. The [CI run 53345684069](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53345684069) passed the factor stage with 0 of the 52 candidates remaining. The auditable reason-by-reason rerun [53345929343](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53345929343) excludes 17 by the certified wrong support count of U and 35 by a certified forbidden prime divisor of U alone. No central or larger partner factoring is needed. Thus the entire coordinatewise-comparable subcase is excluded, without any further partner search. The analytic Matveev cutoff and determinant lifting ensure that the finite sieve covers all possible smaller centers in this subcase, not merely a bounded experiment.

## 5. Primitive shifted exponent structure

There is another structural restriction on the same right branch, independent of the overlap bound. For any one of the four values U,U',N,M, write it as Z−1 with Z=2^j3^k, j>=3, k odd. The support has two primes P,Q with residues 1 or23 modulo24. Let h=gcd(j,k). By the high-right divisor budget of PR280, h is 1 or an odd prime.

Suppose h>1 and W=2^(j/h)3^(k/h). The factors W−1 and Φ_h(W) of Z−1 have disjoint primitive orders: W−1 uses exactly one support prime P, the second factor has a primitive prime Q of order h distinct from P. It may also contain P only when h=P (the common-factor identity for a geometric sum). If j/h=1 or2 then Φ_h(W) is 3 or5 modulo8 respectively, impossible because its prime support is 1 or7 mod8. Hence W divisible24. Write W−1=P^r; P=23 mod24 and r odd. In fact r=1: if r>1, Bang–Zsigmondy at exponent 2r for P^(2r)−1 gives a primitive odd prime in P^r+1=W, necessarily 3, impossible since ord_3(P)<=2. Thus W=P+1 is the shifted prime base exactly.

If h≠P, the geometric sum is Q^e. It is 1 modulo24. If Q=23 mod24 then e is even, giving a forbidden square-repunit equation by Ljunggren (W>=24). In fact even e is impossible also when Q=1 mod24. Thus Q=1 mod24 and e odd: Z−1=P Q^e.

If h=P, LTE gives ν_P(Φ_P(W))=1, since W=1 mod P and the first factor W−1=P. Thus Z−1=P² Q^e. The geometric sum is P Q^e=1 mod24, forcing Q=23 mod24 and e odd.

It follows that in **each matched pair** (U,U') or (N,M), at most one shifted exponent gcd can exceed 1. If both were nontrivial and the W−1 prime were the same P, their two distinct Z-values would be distinct powers of the same P+1; a primitive prime at the greater exponent would forbid equal support. If the W−1 prime switches from P to Q, both primes must be 23 mod24 (each is a lower prime in one representation). That forces h=P in the first factorization and h'=Q in the other, so primitive orders imply P divides Q−1 and Q divides P−1, an impossibility. This closes the simultaneous nonprimitive shifted-exponent subbranch on either pair without height bounds.

## 6. Verification and limitations

Run `python3 odd_order_determinant_cutoff/check.py` for the exact constants and deterministic finite sieve; add `--gp` for the optional PARI-certified secondary sieve. The code does not use primality heuristics for exclusions. Lean verifies determinant parity, parity of every divisor of the determinant, signed congruence lower bounds, product bounds, impossible mutual predecessor divisibility, the numerical log self-cutoff and overlap transfer. Matveev, primitive divisors, Ljunggren, LTE in the full manifold, and the full Diophantine deduction remain written mathematical arguments rather than fully formalized external theorems.

The comparable case is completely excluded by the effective cutoff and certified finite sieve. The non-comparable surviving region requires a large loss in one singleton exponent (and necessarily an increase in the other). This does not resolve the entire odd-order branch, rank six, or Erdős #850.
