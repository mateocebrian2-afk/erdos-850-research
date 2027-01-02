# Right singleton, b=1: exclude every prime multiplier when a=1

Under the six-support right-singleton odd-m setup of [PR 209](../right_single_external_five/README.md), suppose \(b=1\). Retain
\[
 X=2P^c Q^d=2^{v+1}r^a-2,\quad
 Y=2^{u+1}P^e Q^f=2r-2,\quad
 X+1=s^i t^j,\quad Y+1=s^k t^h,
\]
with \(u,v\ge2\), five distinct odd primes \(P,Q,r,s,t\), \(r\equiv1\bmod4\), \(X\equiv6,Y\equiv0\bmod8\). Then \(X>Y\), \(D=X-Y=2mrPQst\), and exactly
\[
 mPQst=2^v r^{a-1}-1. \tag{1}
\]
In particular \(r\ne3,5\) (for 5, \(r-1=4\) has no odd primes). The following conclusions impose no assumption about external 5.

## 1. Small multipliers force a=1

We have \(PQ\le(r-1)/4\) and \(st\le2r-1\). For \(a\ge3\),
\[
 mPQst\ge4r^2-1>8(r-1)(2r-1)/4\ge8PQst.
\]
For \(a=2\), \(2r\equiv1\bmod st\) and \(2^{v+1}r^2\equiv1\bmod st\) give \(2^{v-1}\equiv1\bmod st\). (Multiply the first equality squared by \(2^{v-1}\) and compare with the second.) Thus
\[
 mPQst=2^v r-1>8(r-1)(2^{v-1}-1)/4\ge8PQst.
\]
Hence **\(a\ge2\Rightarrow m>8\)**. This replaces the old m=1 size contradiction, which cannot be transferred unchanged to arbitrary multipliers.

## 2. Equal exponents a=b=1 force 4|v

Equation (1) is \(mPQst=2^v-1\). Since 3 belongs to one of the three positions, it divides the gap and is distinct from r; hence \(3\mid 2^v-1\), so v is even. If 5 belongs to the support it likewise divides \(2^v-1\). Otherwise both right endpoints have residues in \(\{3,4\}\bmod5\) (three consecutive integers avoid 0), and their ratio \(2^v\) is a square modulo 5. Residues 3 and 4 have opposite quadratic characters, hence their residues agree and 5 divides the gap. Since \(r\ne5\), again \(5\mid 2^v-1\). The order of 2 modulo 5 is 4, so \(4\mid v\).

We prove that m cannot be prime, of any size. If m is prime, \(2^v-1\) has exactly five prime factors counted with multiplicity and at most five distinct prime factors. By Bang–Zsigmondy (Zsigmondy 1892, [original reference](https://doi.org/10.1007/BF01692444), see also [Glasby et al., p. 123](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/770F320F7419E0E8494A7D109AC2D9C9.pdf/primitive_prime_divisors_and_the_mathbfnth_cyclotomic_polynomial.pdf)), each divisor \(d>1\) of v, with the sole exception \(d=6\), supplies a distinct prime of order d for 2. Thus \(\tau(v)\le7\). Since \(4\mid v\), factorization of v gives either \(v=2^w\) (\(w\ge2\)) or \(v=4\ell\) for an odd prime \(\ell\). Indeed, a nontrivial odd part requires its divisor count to be exactly 2, and the 2-adic exponent to be exactly 2.

### 2.1. v a power of 2

Each odd prime divisor of \(2^v-1\) has 2-order a power of 2; order 2 gives 3, order 4 gives 5, and larger orders imply residue 1 modulo 8. To generate \(X+1\equiv7\bmod8\), the two center primes must therefore be 3 and 5, both with odd exponents, while both exponents of \(Y+1\equiv1\bmod8\) are even (3 and 5 are independent elements of the group of units modulo 8).

The primes 3 and 5 occur to valuation exactly one in \(2^v-1=\prod_{j=0}^{w-1}(2^{2^j}+1)\): the factors are pairwise coprime (the product of the preceding factors is the next factor minus 2), and the first two are 3 and 5. Hence the odd exponents in X+1 must both be one, since the minimum corresponding valuation in X+1 and Y+1 cannot exceed that in D. Thus \(X+1=15\), incompatible with \(X+1=2^{v+1}r-1\).

### 2.2. v=4\ell, \ell>3

Orders \(2,4,\ell,2\ell,4\ell\) all have distinct primitive divisors (none is 6), giving five distinct primes. Therefore \(2^v-1\) is squarefree; in particular each of P,Q,s,t occurs only once, regardless of whether the fifth prime m equals r. If \(\ell=5\), then \(25\mid2^{20}-1\), contradiction. We may thus take \(\ell\ne3,5\). Every prime divisor other than 3 and 5 has order \(\ell,2\ell,\) or \(4\ell\) and is consequently 1 modulo \(\ell\).

If 3 is a center prime, the other center prime must have residue 5 or 7 modulo 8 to generate 7. Both center exponents of Y+1 are even because the two residues are independent. If the other prime is 7 modulo 8, the exponent of 3 in X+1 must also be even, contradicting the valuation-one bound at 3. If it is 5 modulo 8, both X+1 exponents are odd, hence both equal one by the valuation-one bound. But then \(X+1=st\le2^v-1\), contradicting \(X+1=2^{v+1}r-1\).

Thus 3 is on the left. If 5 is a center prime, the other center prime must be 3 or 7 modulo 8. Since 3 is on the left, a different prime may also be 3 modulo 8. For residue 7 the exponent at 5 is even in both centers, impossible. For residue 3 the exponents on X+1 are both odd, and on Y+1 both even, so both X+1 exponents equal one, again impossible. Consequently 5 cannot be a center prime either.

Now both s,t are 1 modulo \(\ell\), so \(2r-1=Y+1\equiv1\bmod\ell\), implying \(r\equiv1\bmod\ell\). But \(r-1=2^uP^eQ^f\), and neither P nor Q can equal \(\ell\): each is 3, 5, or is 1 modulo \(\ell\), whereas \(\ell>5\). This is a contradiction.

### 2.3. v=12

Here \(2^{12}-1=4095=3^2\cdot5\cdot7\cdot13\); necessarily \(m=3\) and \(\{P,Q,s,t\}=\{3,5,7,13\}\).

If 3 is on the left, the center pair is one of \(\{5,7\},\{5,13\},\{7,13\}\). The pair 5,13 cannot generate 7 modulo 8. In either other pair, the prime with residue 5 has even exponents in both centers, contradicting its valuation one in the gap.

If 3 is at the center, its companion is 5,7 or 13. For 5 or 13, both center exponents in X+1 are odd and those in Y+1 are even. The valuation bound at 3 is two, so the odd X+1 exponent at 3 is one; the companion's exponent is also one. This would give \(X+1\le39\), impossible.

The remaining pair is 3,7. Write
\[
 X+1=7\cdot3^{2K},\qquad Y+1=3^{2H}7^{2J}
\]
with \(K,H,J\ge1\): parity follows from the residues 7 and 1, and the X+1 exponent at 7 is one by its gap valuation. Since the minimum of the two exponents at 3 is at most two and \(X+1>63\), \(K>1\), so \(H=1\). Now the exact identity \(X+1=4096(Y+1)+4095\) gives
\[
 3^{2K-2}=4096\cdot7^{2J-1}+65.
\]
Modulo 5 the left side is a nonzero square, while the right side is \(2^{2J-1}\), a nonresidue. Contradiction.

## Conclusion

**No rank-six odd-m right-singleton configuration with \(a=b=1\) has prime m.** This includes prime multipliers of unbounded size and does not assume 5 is external or absent. Combining with Section 1 and the m=1 result of PR 205, the entire \(b=1\) branch is impossible for odd \(m\le7\). In conjunction with PR 209 and PR 207, all six-support odd-m configurations for \(m=1,3,7\) are excluded under the preceding rank-six reduction; \(m=5\) can still occur only in branches with external 5 and not in this \(b=1\) branch.

For arbitrary m, the two open directions are \(a\ge2,m>8\), and \(a=b=1\) with composite m. The global #850 problem remains open. Lean checks below verify selected algebra, modular implications and exact arithmetic, not the external Zsigmondy theorem or the full structural proof.
