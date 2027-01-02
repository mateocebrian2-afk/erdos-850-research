# Crossed exponents: lifting both determinants, a fifth-power gap bound, and bounded decreases

Continuation of [the odd-order determinant cutoff](../odd_order_determinant_cutoff/README.md), restricted to exactly the same surviving right-high-high C=3 rank-six chart. Neither the general rank-six case nor #850 is claimed solved.

## 1. Two nonzero determinants

Let
```
 X=2^u3^c < Y=2^v3^d, u,v>=3, c,d positive odd, u and v opposite parity,
 U=X−1=A^a B^b, U'=Y−1=A^a' B^b',
 N=2X−1=D^r E^s, M=2Y−1=D^r' E^s'.
 G=gcd(X,Y)=2^m3^n, m=min(u,v), n=min(c,d), gap=Y−X.
 T=log X, H=log Y.
 J=|a*b'−a'*b|, K=|r*s'−r'*s|.
```
The four distinct primes A,B,D,E are congruent to 1 or 23 mod 24; both 2 and 3 have odd multiplicative order at each. PR282 gives J odd and nonzero. We show K is also nonzero, without assuming its parity.

If K=0, positivity and proportional exponent vectors give N=W^i and M=W^j, where W is an odd product of positive powers of D and E and 1<=i<j. Since N,M=7 mod 8, both i,j are odd and j>=3. Now W^j+1=2Y is supported on 2 and 3. The odd quotient
```
 Q=(W^j+1)/(W+1)
```
must therefore be a power of 3 (possibly 1). If W is not −1 mod 3, then Q is prime to 3; if W is −1 mod 3, the elementary lifting-the-exponent identity gives ν3(Q)=ν3(j). Thus Q<=j. On the other hand W>=3 and j>=3 give W^j+1>j(W+1). For example W^(j−1)>=2j−1 by induction, so W^j+1−j(W+1)>0. Contradiction. The elementary quotient inequality is checked in Lean; the proportional exponent decomposition and LTE are written arguments.

## 2. Simultaneous signed lift for the central pair

Use the prior lifted modulus
```
 L=2^m 3^max(1,n−ν3(J)).
```
Then A,B are congruent to their respective signs (the sign is +1 for residue 1 mod24, −1 for residue 23) modulo L and L J>=G.

Since N and M are both −1 modulo 2G, the determinant identities give D^(r*s'−r'*s)=±1 and E^(r*s'−r'*s)=±1 modulo 2G. Normalize each by its sign modulo24. The 2G modulus is divisible by24; hence after normalization the right-hand sign must be +1 even if the determinant is even. Inverting if necessary gives (ε_D D)^K=(ε_E E)^K=1 modulo 2G. Each signed integer is 1 mod24. LTE for 2 (valid because the signed integer is 1 mod4) and 3 now gives
```
 C=2^max(3,m+1−ν2(K)) 3^max(1,n−ν3(K)),
 D=ε_D mod C, E=ε_E mod C, C K>=2G.
```
This deals with the previously missing even-central-determinant case; no parity assumption on K is used.

As L,C>=24, the four primes obey A,B>=L−1>=L/2 and D,E>=C−1>=C/2. Every one of them divides gap: A,B divide U'−U, and D,E divide M−N=2gap and are odd. They are distinct and coprime to G. Thus
```
 gap >= G*A*B*D*E >= G^5 / (4 J^2 K^2).
```
Equivalently G^5<=4 gap J^2 K^2. The exact product chain is formalized in Lean, including the factor of 2 in the central modulus.

Since a log A+b log B=log U<T and a' log A+b' log B=log U'<H, positivity gives J< TH/(log A log B)<TH. The same argument for the central rows gives K<(T+log2)(H+log2)/(log D log E)<TH: T,H>1 and D,E>=23, whose logarithms exceed 2. Consequently the new joint constraint is
```
 G^5 < 4 (Y−X) T^4 H^4.
```
This uses the actual gap, not its estimate by Y, requires no abc or spectral premise, and holds for arbitrary exponent heights in this chart. In particular
```
 log(X/G) > T − [log(Y−X)+log4+4log T+4log H]/5.
```
For H<=2T and T>=128 this is stronger than log(X/G)>0.53 T. Indeed G^5<64 T^8 exp(2T); exp(0.35T)>64 T^8 at T=128 by the exact certificate 8^44>64*128^8*3^44 and e>8/3, and the ratio increases thereafter. Hence G<X^0.47. For any unbounded sequence with H/T tending to 1 the loss fraction has liminf at least 4/5. These are restrictions on hypothetical solutions, not proof of their nonexistence.

## 3. Effective coverage of five bounded decreases

In a non-comparable pair exactly one exponent decreases going from X to Y. Let X/G be the corresponding lost prime power. PR282 (using the explicit Matveev estimate in [Bugeaud–Mignotte–Siksek, Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21)) gives
```
 G < 8*10^17 T^4 sqrt(X).
```
For X/G<=81, this forces exp(T/2)<81*8*10^17 T^4. The exact integer comparison
```
 8^72 > 81*8*10^17*144^4*3^72
```
and monotonicity of exp(T/2)/T^4 for T>=144 prove T<144, hence X<2^216 (log2>2/3). This covers without any bound on Y:
- u decreases by 1, 3 or 5 (odd difference);
- c decreases by 2 or 4 (even difference).

The code enumerates every smaller X below this proven cutoff, in each of the five loss scenarios. It computes the actual overlap exponents m,n for that scenario, and iterates the same justified determinant valuation bound as PR282 using this overlap rather than assuming X divides Y. Retain only X mod5 in {2,4} and (L−1)^2<=X−1. The five lists contain respectively 803,849,896,853,928 scenario rows (4329 total). The deterministic prime sieve through 200000 retains respectively 55,57,58,55,59 rows, or 284 scenario rows from just 66 distinct smaller X. A separate JavaScript computation reproduces these exact counts.

The optional PARI stage certifies every accepted prime using isprime, verifies the factorization product and pairwise coprimality (including stripped factors), and excludes only a certified forbidden divisor, wrong support count or an extra nontrivial cofactor. Unresolved factorization/timeouts are retained. The final assertion requires zero surviving scenario rows before the bounded-decrease subcases can be declared closed.

If the final certified sieve is empty, both absolute differences must satisfy |u−v|>=7 and |c−d|>=6. To see the extra direction: if the 3-exponent *increases* by at most 4 while the 2-exponent drops by a>=7, then Y>X would require 2^a<3^4<2^7, impossible. Similarly an increase of the 2-exponent by at most 5 cannot compensate a drop of the 3-exponent by at least 6. These arithmetic implications are Lean-checked.

## 4. Verification scope

`python3 crossed_gap_determinants/check.py` reproduces the exact constants, 1000 synthetic joint-lift product audits and the finite prime sieve. Add `--gp` for the certified residual factor checks. `Gap.lean` checks the elementary quotient obstruction, weighted determinants, the joint fifth-power inequality and numerical transfer constants. The external Matveev estimate, LTE on signed integers and connection to the original rank-six chart are mathematical arguments, not claimed to be fully formalized in Lean. The finite bounded-decrease claim is contingent on the certified-factor job; arbitrary crossed decreases still remain.
