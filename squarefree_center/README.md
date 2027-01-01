# Squarefree radical gaps: center obstruction and orientation

Complementary continuation of [PR 196](../six_support_m1/README.md). These are partial results for Erdős 850, not a proof of the conjecture. The first result allows arbitrary numbers of support primes and arbitrary exponents.

## 1. Uniform strict change at the center is impossible

Suppose even starts have matching supports and absolute gap equal to the radical of the triple. Write one of the starts as \(2AT\), where \(A\) is the product of the distinct odd primes in the left position and \(T\) is a positive integer supported on \(2\) and those primes. Let \(B\) be the product of the distinct odd primes in the right position. The previously established prime-power exclusion gives \(A,B>1\), and \(\gcd(A,B)=1\). Also
\[
 B\le AT+1,\qquad B\ne T
\]
since \(B\mid (2AT+2)/2\) and every prime of \(T\) belongs to the left position.

If every odd center prime has strictly larger valuation at the other start, the present center is squarefree: the minimum of the two valuations equals one because the gap is squarefree. Let \(W=2AT+1\) be this center, so the gap is \(2ABW\), and the other center is divisible by \(W^2\). Thus
\[
 W\mid 1\pm2AB.
\]
Multiplying by \(T\), using \(2AT=W-1\), gives \(W\mid T\mp B\). But
\[
 0<T+B\le (A+1)T+1<W,\qquad 0<|T-B|<W.
\]
Both signs are impossible. The argument works from either start and does not depend on the ordering or the size of \(A,B,T\). In particular all center valuations cannot strictly increase together, or strictly decrease together, for an even squarefree-gap match. At least one prime fails to increase in each direction.

## 2. Two center primes: only residues 1 and 7 survive

Assume the center has exactly two distinct odd primes. As the gap is even and squarefree, crossed reciprocity ([RECIPROCITY.md](../RECIPROCITY.md)) gives starts \(X\equiv6,\ Y\equiv0\pmod8\). The centers have residues 7 and 1, respectively. Neither prime can have even exponent at both centers, because the minimum of its valuations is one. Furthermore both exponents at the residue-1 center cannot be even: this would force both exponents to be 1 at the residue-7 center and contradict Section 1.

A table on the four odd residues modulo 8 shows that the center primes must have residues \(\{1,7\}\) or \(\{7,7\}\). Indeed 3 and 5 would require both upper exponents even, while combining 7 with 3 or 5 would force the latter prime's exponent even at both centers. No other combinations generate 7.

In particular 3 is not a center prime, and the supplementary quadratic reciprocity symbol \((2/p)\) is 1 for every center prime \(p\).

## 3. Exact six primes, left endpoint having just one odd prime

Use the support pattern from PR 196 (as furnished by multiplicative rank six with exactly six primes):
\[
 X=2r^a,\quad Y=2^{u+1}r^b,\quad
 X+2=2^{v+1}B^c C^d,\quad Y+2=2B^e C^f.
\]
The two center primes are \(s,t\); all five odd primes are distinct. As before \(a,b\) are odd, \(r=3\bmod4\), \(u,v\ge2\). By PR 196 \(a\ne1\); the gap valuation at \(r\) therefore gives \(a\ge3,\ b=1\). The radical gap yields
\[
 BCst=|r^{a-1}-2^u|. \tag{1}
\]

Suppose \(r\ne3\). Since 3 is not a center prime, it is in the right endpoint, say \(B=3\). The endpoint identities imply \(r\equiv-1\bmod3\) and \(u\) even. The odd parts of both right endpoints are \(1\bmod4\) by reciprocity. If \(C\equiv1\bmod4\), both exponents of 3 would be even, impossible for a squarefree gap. Thus \(C\equiv3\bmod4\).

### Forced orientation

For each right prime \(p=3,C\), \(r^a\equiv-1\bmod p\) implies \((r/p)=(-1/p)\). For each center prime \(p=s,t\), \(2r^a\equiv-1\bmod p\) and \((2/p)=1\) give the same equality. Since \(r\equiv3\bmod4\), quadratic reciprocity implies \((p/r)=1\) for **each** of the four primes on the right of (1). Their product is a quadratic residue modulo \(r\).

If \(r^{a-1}>2^u\), the left side in (1) would be congruent to \(-2^u\bmod r\), a nonresidue since \(u\) is even and \(r\equiv3\bmod4\). Contradiction. Consequently
\[
 X<Y,\qquad 2^u>r^{a-1},\qquad BCst=2^u-r^{a-1}.
\]
This eliminates the entire opposite size orientation for \(r\ne3\), without a bound on the exponents.

In particular \(BCst=3\bmod4\). Since \(BC=1\bmod4\), the center has exactly one prime \(s\equiv7\bmod8\) and one prime \(t\equiv1\bmod8\). The exponent of \(s\) at \(X+1\) is odd, at \(Y+1\) even, so the former equals 1. The exponent of \(t\) at \(Y+1\) equals 1: otherwise that at \(X+1\) is 1, giving uniform strict increase, which Section 1 excludes. We have the crossed shape
\[
 X+1=s t^j,\quad Y+1=s^{2k}t,\quad
 s^{2k-1}-t^{j-1}=2rBC,\qquad j,k\ge1.
\]
This also forces \(k\ge1\) and gives an additional exact equation rather than a heuristic independence estimate.

Because \(u\) and \(a-1\) are even, (1) now has the coprime odd factorization
\[
 (2^{u/2}-r^{(a-1)/2})(2^{u/2}+r^{(a-1)/2})=3Cst.
\]
The two factors are positive and coprime, since a common odd divisor divides both a power of 2 and a power of \(r\). Each factor is a quadratic residue modulo \(r\) by the preceding prime-by-prime argument. Reducing either factor modulo \(r\) yields \((2/r)^{u/2}=1\). In particular \(r\equiv3\bmod8\) forces \(4\mid u\).

## 4. An elementary bound on the odd exponent

For odd \(h>1\) and odd \(z\ge3\), the integer \((z^h+1)/(z+1)\) is odd and strictly greater than \(h\) (group the alternating sum into positive pairs and its final 1). If all its prime factors already divide \(z+1\), odd-prime lifting gives \(v_p((z^h+1)/(z+1))=v_p(h)\), so the quotient divides \(h\), a contradiction. Thus extending an odd exponent by a factor \(h>1\) necessarily introduces a new odd prime. Along a chain of odd divisors of \(a\), this gives
\[
 \Omega(a)+\omega_{\rm odd}(r+1)\le2
\]
since the odd prime support of \(r^a+1\) is exactly \(\{B,C\}\).

If \(r\ne3\), \(3\mid r+1\). As \(a>1\), necessarily \(r+1=2^v3^c\) (with \(c\) here the valuation of \(r+1\), not necessarily the earlier right-endpoint exponent), and \(a=\ell\) is an odd prime. The second right prime \(C\) is new, so it has order \(2\ell\) for \(r\bmod C\): its order divides \(2\ell\) but cannot divide \(\ell\) or equal 2. Thus \(C\equiv1\bmod 2\ell\), in addition to \(C\equiv3\bmod4\).

If \(r=3\), \(r+1=4\), so \(\Omega(a)\le2\). To exclude \(a=\ell m\) for distinct odd primes, use
\[
 Q_\ell=(3^\ell+1)/4,\qquad Q_m=(3^m+1)/4.
\]
Their gcd is 1 (the gcd of \(3^\ell+1,3^m+1\) is 4), and each is greater than 1. They consume the two odd primes of \(3^{\ell m}+1\). Lifting then gives \(Q_{\ell m}/(Q_\ell Q_m)\mid\ell m\). Yet that quotient equals
\[
 \frac{4(3^{\ell m}+1)}{(3^\ell+1)(3^m+1)}>3^{\ell m-\ell-m}>\ell m
\]
for distinct odd primes \(\ell,m\ge3\) (one is at least 5, so \(\ell m-\ell-m\ge\ell+m-1\)). Contradiction. Thus \(a=\ell\) or \(\ell^2\) for an odd prime \(\ell\).

## 5. The exceptional base 3

For \(r=3\), odd \(a\) gives \(v_2(3^a+1)=2\). The odd right part \((3^a+1)/4\) is \(1\bmod4\) by reciprocity. Reduction modulo 16 therefore forces \(a\equiv1\bmod4\).

The Legendre-symbol argument in Section 3 applies prime by prime irrespective of whether \(r=3\). All four other odd primes are \(1\bmod3\). The gap quotient in (1) is therefore \(1\bmod3\), giving the exact orientation
\[
 u\ \text{even}\Rightarrow X<Y,\qquad
 u\ \text{odd}\Rightarrow X>Y.
\]
If \(u\) is odd, compare \(3^a\equiv-1\) and \(2^u3\equiv-1\) modulo each right prime; taking quadratic symbols shows that \((2/p)=1\) for both right primes. They are consequently \(1\) or \(7\bmod8\), and cannot consist of one of each: that would force the exponent of the residue-7 prime even at both right endpoints. Hence their product \(BC\equiv1\bmod8\). Now \(BCst=3^{a-1}-2^u\equiv1\bmod8\), since \(u\ge3\), so the two center primes must both be \(7\bmod8\). Also the odd part \((3^a+1)/4\) is \(1\bmod8\) (its prime residues are ±1 and it is already 1 modulo 4). The residues of \(3^a\) modulo 32 at \(a=1,5\bmod8\) are 3 and 19; only 3 is possible. Thus \(8\mid a-1\) in the odd-\(u\) branch.

## 6. Eliminate the exponent three and constrain the right endpoint

For \(r\ne3\), the forced orientation \(X<Y\) implies at least one of the exponents \(c,d\) in \(r^a+1=2^v3^c C^d\) equals 1. Otherwise squarefree gap forces both corresponding exponents at the right endpoint of \(Y\) to be 1. Then \(Y+2=6C<X+2\), contradicting the orientation.

If \(a=3\), factor \(r^3+1=(r+1)(r^2-r+1)\), with \(r\equiv-1\bmod3\). The second factor has exact 3-adic valuation one (write \(r=-1+3z\), so \(r^2-r+1=3(1-3z+3z^2)\)). Hence \(c\ge2\) and necessarily \(d=1\). But
\[
 r^2-r+1=3C,
\]
impossible modulo 4: the left side is 3, while \(C\equiv3\bmod4\) makes the right side 1. This eliminates \(a=3\). For \(r=3\) the exponent 3 was already excluded by \(a\equiv1\bmod4\). Thus every surviving chart in this support pattern has \(a\ge5\).

More generally for \(a=\ell>3\), the quotient \((r^\ell+1)/(r+1)=C^d\), by lifting at 3. Modulo 4 this quotient is \(\ell\), so \(d\) is even for \(\ell\equiv1\bmod4\), odd for \(\ell\equiv3\bmod4\). If \(d>1\), necessarily \(c=1\), that is, \(r=3\cdot2^v-1\). Thus the subcase \(c\ge2\) forces \(d=1\) and \(\ell\equiv3\bmod4\), hence \(\ell\ge7\).

Finally the difference-of-squares factors in Section 3 are both greater than one: if \(2^{u/2}-r^{(a-1)/2}=1\), then the odd exponent \((a-1)/2\) must equal 1 (an even exponent gives \(r^n+1=2\bmod8\), and an odd exponent greater than 1 gives a nontrivial odd geometric factor). But \(a=3\) is excluded. Therefore the four distinct primes partition into two nonempty coprime factors; there are only seven unordered partitions to examine, each with still-unbounded parameters.

## Remaining frontier

The case \(r\ne3\) is reduced to one orientation, a prime odd exponent at least five, a crossed center, and two coprime factors partitioning four distinct primes. The exceptional \(r=3\) has the orientation and residue restrictions of Section 5, but remains open for prime or prime-square exponents. Other support patterns, nonsquarefree gaps and arbitrary rank six remain open.

The Lean file checks the general signed divisibility contradiction and finite parity implications. The reciprocity, odd-prime lifting and order arguments are written proofs, not claimed as fully kernel-formalized.
