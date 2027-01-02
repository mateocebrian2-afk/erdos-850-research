# Entire left singleton excluded for odd m by a Fermat-prime contradiction

Continuation of [PR 234–235](../left_single_two_external_base_reduction/README.md) and [PR 237](../two_external_pell_orders/README.md). Their initial squareclass and center-splitting argument is independent of the number of external primes. We use it to eliminate the entire rank-six odd-m **left-singleton** orientation, not only the two-external case.

Under the preceding exact-six support and odd-m reduction, PRs 207, 220, 224 give a=1 and r=7 modulo8, r=−1 modulo3, r=1 modulo5, b odd, u divisible4, v odd. Write
\[
 X=2r,\quad Y=2^{u+1}r^b,\quad
 r+1=2^v3^c C^d,\quad 2^u r^b+1=3^e C^f.
\]
The right odd primes are 3,C, the two distinct centers s,t, all different from r and from each other.

By PR 234 Section 1 we have c,d positive even, \(r+1=2R^2\), \(R=2^{(v-1)/2}3^{c/2} C^{d/2}\), v≥5; the split
\[
 2R-1=s^i,\qquad 2R+1=t^j
\]
with s=7 modulo8, i odd, t=1 modulo8; furthermore \(t=-1\bmod3,\ (t/5)=-1,\ j=2\bmod4\). These last facts follow from the nonsquare Y center and the residues of the X and Y centers modulo3,5 (the proof does not count external primes). We repeat the decisive consequences rather than assuming anything about g or the gap factors.

## 1. The exponent j equals two

The center identity yields
\[
 t^j-1 = 2R = 2^{(v+1)/2}3^{c/2} C^{d/2}.
\]
Thus its only odd prime factors are 3 and C. Also \(t+1\) divisible by 3 (t=-1 modulo3), so \(t+1\) is not a power of2.

Use the [Bang–Zsigmondy primitive-divisor theorem](https://zenodo.org/records/2131326) in its order formulation. For every divisor \(d_0>1\) of j there is an odd prime dividing \(t^{d_0}-1\) with order exactly \(d_0\) for t. The possible exception at order two when t+1 is a power of2 does not apply; neither does base two/order six. These distinct primitive primes all divide \(t^j-1\), which has only two odd primes available. Hence j has at most two divisors greater than one.

But \(j=2\bmod4\). If j>2 then \(j=2m\) with m odd>1, and 2,m,j are three distinct divisors greater than one. Contradiction. Consequently
\[
 \boxed{j=2,\qquad t^2-1=2R.}
\]

## 2. t must be a Fermat prime

The two even integers \(t-1,t+1\) have gcd2. Their product is \(2R\), supported on 2,3,C, with both odd primes occurring. Prime 3 divides t+1, not t−1. Also t=1 modulo8, so the 2-adic valuation of t+1 is exactly one.

Suppose C divides t−1. Then
\[
 t+1=2\cdot3^h,\qquad h=c/2>0,
\]
while t−1 has C as its only odd prime. Reduction modulo8 gives \(3^h=1\bmod4\), so h even. Since t is a nonresidue modulo5, the possibilities \(2\cdot3^h-1\) modulo5 at even h force \(h=2\bmod4\): h=0 modulo4 would give t=1 (residue), while h=2 modulo4 gives t=2 (nonresidue).

Put \(h=2k\) with k odd. Then
\[
 t-1=2(3^h-1)=2(3^k-1)(3^k+1).
\]
The factors \(3^k-1,3^k+1\) have gcd2. If k>1, the minus factor is 2 modulo8 and exceeds two, hence contains the unique odd prime C. The plus factor must be a pure power of 2. This is impossible for odd k>1, because
\[
 3^k+1=4(3^{k-1}-3^{k-2}+\cdots-3+1)
\]
has an odd quotient greater than one. If k=1 then h=2, t=17 and \(t-1=16\), contradicting that C divides t−1.

Therefore **\(t-1\) is a power of 2**. Write \(t=2^a+1\). Since t is prime, a is a power of 2 (an odd divisor >1 of a would factor 2^a+1 via a sum of odd powers). As t=1 modulo8, a≥3, hence \(a=2^k,\ k\ge2\).

Since \(t-1\) has no odd prime, both 3 and C divide \(t+1\), giving
\[
 \boxed{2^{a-1}+1=3^{c/2} C^{d/2}.}
\]

## 3. No such Fermat prime can give prime r

Put \(n=a-1=2^k-1\), odd. The last identity says \(2^n+1\) has exactly the two distinct odd primes 3,C. For every divisor \(d_0>1\) of n except \(d_0=3\), Bang–Zsigmondy supplies a primitive prime of exact order \(2d_0\) for 2 (the order-six exception is explicitly omitted). This prime divides \(2^{d_0}+1\mid2^n+1\) and cannot be 3, which has order two. Thus it must be C, and different such divisors require different primes. Hence
\[
 \#\{d_0>1:d_0\mid n,\ d_0\ne3\}\le1.
\]

If k is even, \(3\mid n\). The displayed budget then gives at most three divisors of n, hence n=3 or n=9. More directly, if \(n=3m\) with m>1 other than 3, then m and n are two distinct divisors greater than one, neither 3. The value n=9 gives a=10, not a power of2. The value n=3 gives \(t+1=2(2^3+1)=18\), which has no C. Both impossible.

If k is odd, \(a=2^k\equiv2\bmod3\). Consequently \(2^a\equiv4\bmod7\), \(t\equiv5\bmod7\). Using \(t^2=2R+1\) and \(r=2R^2-1\),
\[
 2R\equiv5^2-1\equiv3\bmod7,\quad R\equiv5\bmod7,\quad
 r\equiv2\cdot25-1\equiv0\bmod7 .
\]
But t≥17 gives \(R=(t^2-1)/2\ge144\) and r>7, contradicting primality of r.

Both k parity cases contradict the necessary Fermat-prime structure.

## Conclusion

**Every rank-six odd-m left-singleton configuration is impossible, irrespective of how many external gap primes occur or how large their multiplicities are**, under the prior exact-six and odd-m support reduction. The proof uses the exponent-one reduction, squareclass and center split, Bang–Zsigmondy, and elementary prime-power/modular factorizations. In particular it closes the entire left branch with exactly two external primes, stronger than the original g=2 contradiction one could obtain from the Fermat center alone.

Only the right-singleton pattern b=1 remains among odd-m rank-six matches; the even-m and larger-support families remain open. No unrestricted solution of #850 is claimed. The new divisor-budget transfer and finite modular impossibility are checked in Lean; the classical primitive-divisor theorem and prior structural reductions are written external inputs.
