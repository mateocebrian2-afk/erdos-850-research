# Two-external frontier: another left Pell exclusion and all-changing both-center right branch

Continue [PR 234–235](../left_single_two_external_base_reduction/README.md) and [PR 233](../right_single_one_external_center_closure/README.md) under the prior exact-six support, odd-m reduction. The two results below are independent. In particular neither claims to close all two-external configurations.

## 1. Left singleton: exclude the last branch with the residue-7 center decreasing and C=1 mod 8

Use the notation of PR 234–235:
\[
 X=2r,\quad Y=2rZ^2,\quad r+1=2^v3^cC^d,\quad
 rZ^2+1=3^eC^f,\quad Z=2^wr^\eta,\quad w=2\bmod4,\ \eta\text{ odd}.
\]
Here r=7 modulo8, u=2w≥12, b=2η+1, 5 and q are the external primes in plus and minus respectively. Center s=7 modulo8 grows or decreases, center t=1 modulo8; X exponents at s,t odd/even, Y exponents even/odd. The X right exponents c,d even, the Y C exponent f odd.

Assume C=1 modulo8 and s decreases. PR 234–235 Section 6 shows C then decreases too; 3 and t grow. Write \(\alpha,\beta,\gamma,\delta,k_5\) for the gap valuations at 3,s,C,t,5. The plus factor contains C, and:
* \(\alpha,\beta,k_5\) are even (from its residue 1 modulo8);
* \(\gamma=f\) is odd, since C decreases;
* if t is in plus, \(\delta=j\) is even (t grows, its X exponent even).

Thus \(Z+1=C A^2\) for a positive integer A. Since w even, η odd, \(Z=r B^2\) with \(B=2^{w/2}r^{(\eta-1)/2}\) positive even. On the other hand C=1 modulo8 gives e even and f odd, so \(rZ^2+1=C U^2\) for a positive integer U. These give
\[
 CA^2-rB^2=1,\quad CU^2-rZ^2=1.
\]
Put \(R=rB^2>1\), \(L=Z/B=2^{w/2}r^{(\eta+1)/2}\) positive even. Then
\[
 CA^2-R=1,\qquad CU^2-R L^2=1 .
\]
This is precisely the forbidden plus-form Pell configuration proved (and kernel-formalized) in PR 220. No bound on w,η or q has been used.

**Therefore s grows in every remaining two-external left singleton**, in either C=1 or C=3 modulo8. For C=1, PR 235's remaining chart is that 3 is unchanged with excess gap valuation and C grows. For C=3, exactly one right prime decreases while the other grows.

## 2. Coprimality of the left exponents (valid for arbitrary external count)

In the left-singleton pattern with a=1, r=7 modulo8, r=−1 modulo3 and r=1 modulo5, we have \(4\mid u\). The restrictions of PR 234 Section 1 on center residues and their parity hold independently of external count. We claim
\[
 \boxed{\gcd(u,b)=\gcd(u+1,b)=1}.
\]

Suppose \(d_0=\gcd(u,b)>1\), necessarily odd, and write \(A=2^{u/d_0}r^{b/d_0}\). Then \(A^{d_0}+1=3^e C^f\). Every divisor \(l>1\) of \(d_0\) supplies a primitive prime of order \(2l\) for A by Bang–Zsigmondy (base A even≥14, none of the exceptions); each is disjoint from \(A+1\). Since 3 divides \(A+1\) (the base exponent of 2 even and that of r odd), the two-prime support forces \(d_0\) prime and \(A+1\) a pure power of 3. But \(u/d_0\) is a multiple of4, so \(A+1=1\bmod8\) is a square. The nonsquare lemma of PR 234 Section 3 applies to any \(A=2^{w'}r^{\eta'}\) (r+1 has odd factors and r=7 modulo8), contradiction.

Suppose \(d_1=\gcd(u+1,b)>1\), necessarily odd, let \(A=2^{w'} r^{\eta'}\) with \(w'=(u+1)/d_1,\eta'=b/d_1\) odd. Then \(A^{d_1}+1=Y+1=s^k t^h\), exactly two odd primes. As above, \(d_1\) is an odd prime, \(A+1\) is a pure prime power \(L^z\) with \(L\in\{s,t\}\), and the quotient
\[
 F=(A^{d_1}+1)/(A+1)
\]
has a primitive prime K equal to the other center prime, with possibly an additional overlap \(d_1=L\) to valuation one (LTE). These are the only options.

If \(w'\ge3\), \(A+1=1\bmod8\). It cannot be a power of s=7 modulo8 (exponent even would make a square), so L=t=1 modulo8. Also \(F=1\bmod8\), hence the exponent at s in F even. If no overlap then F is a square, excluded by [Ljunggren's signed-base square geometric quotient theorem](https://msleziak.com/temp/Ljunggren.pdf) applied to base −A and odd \(d_1>1\). (The two exceptional positive bases do not apply.) If overlap \(d_1=t\) then h=z+1 is odd by nonsquare Y center and its residue1, so z even and A+1 square. Either way contradiction.

If \(w'=1\), then \(A=6\bmod8\) and A+1=7 modulo8, so L=s. In this case \(F=1-A+A^2+\cdots+A^{d_1-1}\equiv7\bmod8\) (all terms past \(A^2\) vanish modulo8). Since K=t=1 modulo8, an overlap is necessary, hence \(d_1=s\). Then \(u+1=w'd_1=s\), incompatible with \(u+1=1\bmod4\) and \(s=7\bmod8\). This finishes the second coprimality.

## 3. Right singleton with both 3,5 center: no common exponent can stay unchanged, even for arbitrary g and external count

This strengthens PR 233. Work with right singleton b=1, arbitrary odd multiplier, center primes 3 and5:
\[
 X/2=P^cQ^d=2^v r^a-1,\quad Y/2=r-1=2^uP^eQ^f,\quad
 X+1=3^i5^j,\quad Y+1=3^{2H}5^{2J}=W^2 .
\]
Here r=1 modulo4, a odd, v even, \(r=−1\bmod3,\ r=3\bmod5\), and i,j odd (earlier reciprocity and PR 214). The center exponents differ by parity. We show that both left exponents also differ. This proof includes **a=b=1**.

Suppose an unchanged left prime P, so c=e and d>f; put n=d−f>0. As in PR 233, \(Q^n=2^u\bmod3,5\); n even would force u even and a common left squareclass, contradicting PR 220 using the even square multiplier \(2^v r^{a-1}\). Hence n odd and \(Q=1\bmod4\) from equality of odd-part residues 3 modulo4.

We have v≥4: \(P,Q\mid2^v-1\) because r=1 modulo each, and v=2 would force both equal 3. Thus X/2=7 modulo8. Unlike PR 233 we have not assumed g=2, so Q can be 1 or 5 modulo8. For Q=1 modulo8 the entire proof of PR 233 applies (the later derivation needs only Q=1, P=7, odd n and the two smooth solutions, not the gap exponent g). We give the additional Q=5 case.

Since Q=5 modulo8, either P=3 modulo8 with d odd, f even, e=c odd, or P=7 modulo8 with d even, f odd, e=c odd. This follows from the X residue 7 modulo8. As in PR 233, \(W-1,W+1\) split as a positive power of P and a positive power of Q with respective valuations at 2 being 1 and u, in some orientation. Neither is pure2: W=2^k+1 would make k both odd and even because 3,5 divide W, while W=2^k−1 supported only on3,5 forces k=4 by primitive divisors, giving W=15,r=113 with only one odd left prime at r−1.

### 3.1. Q=5, P=3, d odd and f even

Q^f is a square. It cannot be the odd part in W−1: the relation \(2^\lambda Q^f=-1\bmod3\) requires λ odd, while the quadratic character modulo5 of \(2^\lambda Q^f=-1\bmod5\) requires λ even. Thus \(W+1=2^\mu Q^f\), and its residue 1 modulo5 forces μ even. Consequently \(W-1=2P^e\). Modulo16 this is 6 since P=3 modulo8 and e odd, so W+1=8 modulo16, with valuation exactly three, contradicting μ even.

### 3.2. Q=5, P=7, d even and f odd

We first show P in W−1. If \(W+1=2P^e\), then W+1=14 modulo16 and W−1=12 modulo16, with valuation two; but \(4Q^f=4\bmod16\) (Q=5 modulo8,f odd), contradiction. If \(W-1=2Q^f\), then W−1=10 modulo16, W+1=12 modulo16, so u=2. Now \(Q^n=2^u\bmod5\) and n odd give Q a quadratic residue modulo5; then \(2Q^f\) has negative character, contrary to \(W-1=-1\bmod5\). Thus P in W−1 and Q in W+1:
\[
 W-1=2^\lambda P^e,\quad W+1=2^\mu Q^f .
\]
If μ=1, W+1=10 modulo16 and W−1=8 modulo16, with valuation exactly three, so u=3 and W=1 modulo8. Then W is a square \(A_0^2\) supported on3,5; \((A_0-1)(A_0+1)=2^uP^e\) forces one pure2 factor. As in PR 233, \(A_0-1\) cannot be pure2 and \(A_0+1\) pure2 forces \(A_0=15\). This gives W=225 and \(r=25313=17\cdot1489\) composite. Therefore μ=u and λ=1. Hence W=7 modulo8, H,J odd, and \(W=15A^2,\ W-1=2P^e\), with A supported on3,5.

Since d even, \(X+1=15S^2\) and \(X/2=P^e Q^d\), with S supported on3,5. These yield two distinct positive solutions of
\[
 15x^2-2P y^2=1
\]
with x supported on3,5, exactly as in PR 233 Section 4. The elementary smooth-coordinate uniqueness lemma proved there excludes this. Thus Q=5 is also impossible.

**Theorem.** In every right singleton b=1 with 3,5 both at center, arbitrary odd m and no restriction on g, **all four non-singleton odd supporting exponents differ** between X and Y. In particular every corresponding gap valuation equals the minimum of the two exponents.

## 4. Consequence for exactly two external primes, 3 and 5 both center, a>1

Let \(a=1+g\eta,\ v=gw,\ Z=2^wr^\eta,\ \gcd(w,\eta)=1,\ g\) even. The exact gap \(D=2r(Z^g-1)\) has common odd supporting primes P,Q,3,5 and two external primes. By Section 3, the product of all supporting gap powers is at most \((r-1)(2r-1)/2^u\).

In fact **each base factor \(Z-1,Z+1\) contains an external prime**. If η≥2, \(Z-1\ge2r^2-1\) already exceeds the entire bound. If η=1, w=1 is the excluded resonance a=v+1 by PR 212; set \(K=2^{w-1}>1\). A hypothetical support-only base factor H=L S, where L is left support powers and S center powers, has \(L\le r-1,\ S\mid2r-1\). As \(Z=K(2r)\), minus gives \(S\mid K-1\), plus \(S\mid K+1\). Then \(Z-1>(r-1)S\) or \(Z+1>(r-1)S\) (for plus with S≥3 use \(K\ge S-1\), S=1 immediate), contradiction.

The two base factors are coprime, so each has exactly one of the two external primes. If \(4\mid g\), \(Z^2+1\) is coprime to both bases, hence support-only, impossible by its size. If any odd prime \(\ell\mid g\), the two coprime quotients \(F_\pm=(Z^\ell\pm1)/(Z\pm1)\) can only contain an external prime through overlap with the corresponding base factor, and then that prime must be \(\ell\), by the geometric quotient modulo a base prime. At most one of them can thus contain an external prime. The other is support-only yet at least \(Z^2-Z+1>(r-1)(2r-1)\), impossible.

Hence for the 3,5-center right singleton, a>1 with exactly two external primes, **g=2, with one external prime in each base factor and no unchanged supporting exponent**. This sharply limits the right-side case but leaves it open (also a=b=1 is not excluded by this factor-size step).

All claims are unbounded under the preceding rank-six odd-m support reductions. Classical inputs and the already established smooth-coordinate and Pell lemmas are cited explicitly; selected new parity and size implications are separately checked in Lean.
