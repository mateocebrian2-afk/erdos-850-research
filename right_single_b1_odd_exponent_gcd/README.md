# Right singleton b=1: coprime exponent dichotomy and exact multiplier valuations

Continuation of [PR 214](../right_single_b1_even_a_closure/README.md). Work with the rank-six odd-m right-singleton pattern, b=1, \(r\equiv1\bmod4,\ r\ge61\):
\[
 X/2=2^v r^a-1=P^cQ^d,\quad r-1=2^uP^eQ^f,\quad
 X+1=2^{v+1}r^a-1=s^i t^j,\quad Y+1=2r-1=s^k t^h,
\]
where \(u,v\ge2,\ P,Q,r,s,t\) are distinct odd supporting primes,
\(mPQst=2^v r^{a-1}-1\). PR 214 gives a odd, v even, and \(E=|v+1-a|>0\) not a power of 2. If 5 is not external, it belongs to the support (left or center). The prime 3 is always in the support (left or center). No numerical upper bound on m is used.

## 1. Coprimality from the two-prime budget

Put \(d_L=\gcd(v,a),\ d_C=\gcd(v+1,a)\). Both are odd. If either is greater than one, define \(Z=2^w r^n\) with \(w=v/d_L,n=a/d_L\), or \(w=(v+1)/d_C,n=a/d_C\), respectively. Then the associated left odd part or center is \(Z^d-1\) with exactly two distinct prime divisors. By Bang–Zsigmondy every divisor of \(d>1\) gives a separate primitive prime, each disjoint from the nontrivial factor \(Z-1\). None of the exceptional cases applies (Z even ≥2r≥122). Thus \(\tau(d)\le2\): d must be prime. A prime q=3 or 5 cannot be the primitive prime of odd order d, since \(d\nmid q-1\). If such q occurs at the relevant position, \(Z-1\) must be a pure power \(q^\alpha\).

### Center contains 3 or 5

If \(d_C>1\), then w and n are odd. For w≥3, \(Z-1\equiv7\bmod8\), impossible for a power of 3 or 5. Thus w=1. Since \(r\equiv1\bmod4\), \(Z-1=2r^n-1\equiv1\bmod8\), hence \(\alpha\) is even. This gives
\[
  (q^{\alpha/2})^2+1=2r^n.
\]
If n>1 (odd), Størmer's theorem excludes it; see Cohn's [Perfect Pell Powers, lemma on p. 201](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FC63F15647E84273C77B910D003C0192/S0017089500031207a.pdf/perfect_pell_powers.pdf). If n=1, \(Z-1=Y+1\) cannot be a pure prime power because the center contains two distinct primes. Contradiction.

**Theorem 1. Whenever the center contains 3 or 5, \(\gcd(a,v+1)=1\).**

### Left contains 5, or left contains 3 and center 5

If \(d_L>1\), then w is even and n odd. If 5 is on the left, \(Z-1=5^\alpha\), but for w=2 it is 3 modulo 8, and for w≥4 it is 7 modulo 8; neither is possible for a power of 5.

If 3 is on the left and 5 at the center, then \(Z-1=3^\alpha\). For w≥4 it is 7 modulo 8, impossible. Hence w=2 and \(Z-1=4r^n-1\). As \(r\equiv1\bmod4\), reduction modulo 16 gives \(3^\alpha\equiv3\bmod16\), hence \(\alpha\equiv1\bmod4\). In particular \(3^\alpha\equiv3\bmod5\). But 5 at the center implies \(r\equiv3\bmod5\); with n odd, \(4r^n-1\) is 1 or 2 modulo 5, never 3. Contradiction.

**Theorem 2. If 5 is on the left, or 3 is on the left and 5 at the center, \(\gcd(a,v)=1\).**

Consequently, without external 5, if 3 and 5 occur at different positions then
\[
 \boxed{\gcd(a,v(v+1))=1.}
\]
And regardless of how 3,5 are placed in that branch, \(\gcd(a,v)>1\) and \(\gcd(a,v+1)>1\) cannot coexist.

## 2. Exact valuations at 3 and 5, using the coprimality

Let q be a center prime equal to 3 or 5, and write \(x=\nu_q(X+1), y=\nu_q(Y+1)\). Then y is positive even: to generate 7 modulo 8 with a residue 3 or 5 the other center prime is a complementary nonidentity residue, and residue 1 of Y+1 forces both exponents even. By section 1, \(\gcd(a,v+1)=1\). Put \(e=\nu_q(2^E-1)=1+\nu_q(E)\) by the requisite order divisibility and LTE.

The exact signed relations of PR 214 compare the valuations of \((2r)^a-1\) and \(2^E-1\). The former valuation is \(y+\nu_q(a)\) by LTE. If \(q\mid a\), then \(q\nmid v+1\), hence \(q\nmid E\). Thus e=1<y+\nu_q(a), giving x=1. In particular growth of the q exponent requires \(q\nmid a\).

* If x<y, then \(x<y+\nu_q(a)\), which forces \(e=x\).
* If x>y, necessarily \(q\nmid a\), so the two summands must have equal q-valuation \(e=y\).
* If x=y, then \(e\ge y\) by the center resultant (both centers divisible by \(q^y\)).

For unequal exponents \(\nu_q(D)=\min(x,y)\) since their difference cannot have larger valuation. Therefore
\[
 \boxed{x\ne y\ \Longrightarrow\ \nu_q(m)=\nu_q(E)=\min(x,y)-1.} \tag{1}
\]
A growing exponent at q in particular satisfies \(\nu_q(E)=y-1\), odd positive.

If **both 3 and 5 are center primes**, the exponents x of each are odd (product residue 7 modulo 8), while y of each are even. Hence both comparisons are unequal, and (1) gives **equality of the full 3- and 5-primary parts of m and E**. At least one q exponent grows because \(X+1>Y+1\), so at least one of \(\nu_3(m),\nu_5(m)\) is odd. This rules out the entire 3,5-center branch when m is a square, or more generally when both these valuations of m are even. If both center exponents grow, \(3^{y_3-1}5^{y_5-1}\mid E\), yielding \(15E\ge2r-1\).

There is an analogous exact relation on the left. For \(q=3\) or 5 on the left in the no-external-5 branch, Theorem 2 gives \(\gcd(a,v)=1\). Put \(x_L=\nu_q(X/2),y_L=\nu_q(r-1)\). The comparison of \(2^v(r^a-1)\) with \(2^v-1\) has valuations \(y_L+\nu_q(a)\) and \(1+\nu_q(v)\). Repeating the preceding argument with v instead of E establishes
\[
 \boxed{x_L\ne y_L\ \Longrightarrow\
 \nu_q(m)=\nu_q(v)=\min(x_L,y_L)-1.} \tag{2}
\]
Also growth requires \(q\nmid a\), and if \(q\mid a\) then \(x_L=1\). Unlike the center, the left Y exponents need not be even, so do not import the center parity conclusion.

## 3. A primitive-order budget for the actual gap

Suppose \(a\ge3\) odd. Put
\[
 g=\gcd(v,a-1),\quad w=v/g,\quad \eta=(a-1)/g,\quad Z=2^w r^\eta,\quad
 z=\#\{p\mid m:p\nmid 2rPQst\}.
\]
Then g even, \(Z\ge2r\), and \(mPQst=Z^g-1\) with r **not** dividing this last number. Thus \(\omega(Z^g-1)=4+z\). All nontrivial divisors of g supply independent primitive primes and \(Z-1>1\) supplies one additional prime. Consequently \(\tau(g)\le4+z\).

There is an improved inequality if 5 is not external:
\[
 \boxed{\tau(g)\le3+z.} \tag{3}
\]
Indeed both 3 and 5 divide \(Z^g-1\). The prime 3 always divides one of \(Z-1,Z+1\). If 5 also divides one of these, they cannot both be pure prime powers: otherwise the two must be powers of 3 and 5, in some order. For w≥3, \(Z-1\equiv7\bmod8\) prevents this. For w=2 the residues 3 and 5 force odd exponents, and PR 214 Lemma A would give Z=4. For w=1 the residues 1 and 3 force an even power of 5 and an odd power of 3 with difference 2; the elementary argument in [PR 209, section 3](../right_single_external_five/README.md) shows Z=26 only (factor the cubic \(W^2+2=3^c\) in the norm-Euclidean ring \(\mathbb Z[\sqrt{-2}]\)). Both possibilities contradict \(Z\ge122\). So the two base factors contain at least three distinct primes; the \(\tau(g)-2\) primitive primes of orders >2 are different from these, giving (3).

If 5 does not divide \(Z\pm1\), its order for Z must be 4; thus \(4\mid g\) and \(5\mid Z^2+1\). This last factor has at least two distinct primes. Otherwise it would be a power of 5, contrary to \(Z^2+1>5\) and Lebesgue's [1850 theorem](https://www.numdam.org/item/NAM_1850_1_9__178_0/) that an integer square plus 1 is not a nontrivial perfect power. (The even exponent case is immediate from the gap between consecutive squares.) All primes of \(Z^2+1\) have base-Z order 4 and are distinct from the primes of \(Z\pm1\) and primitive primes of other orders. Again (3) follows.

### A stronger dyadic budget: z≥ν₂(g)−1, independently of external 5

In fact
\[
 \boxed{z\ge \nu_2(g)-1.} \tag{4}
\]
If g is not a power of 2 and \(j=\nu_2(g)\ge1\), \(\tau(g)\ge2(j+1)\), so the baseline budget \(z\ge\tau(g)-4\ge j-1\) gives the result (for j=1, z≥0). It remains to take \(g=2^j\), \(j\ge2\).

First observe that \(Z+1\) cannot be a square. If it were \(W^2\), the two even factors \(W-1,W+1\) would have product \(2^w r^\eta\) and gcd 2. As in PR 214 Lemma B, either \(W=3\) (impossible) or the factors are \(2r^\eta,2^{w-1}\); since \(r^\eta\equiv1\bmod4,\ r\ge61\), one must have \(r^\eta=2^{w-2}+1\). An odd \(\eta>1\) makes \((r^\eta-1)/(r-1)\) odd >1, while even \(\eta>0\) makes \(r^{\eta/2}\pm1\) powers of 2 differing by 2, yielding \(r^{\eta/2}=3\), impossible. Hence \(\eta=1\) and \(r-1\) a power of 2, contrary to \(r-1=2^uP^eQ^f\).

Consider the \(j-1\) pairwise coprime odd factors
\[
 Z^2+1,\quad Z^4+1,\quad\ldots,\quad Z^{2^{j-1}}+1.
\]
Every prime divisor of these factors is 1 modulo 4. Each factor that contains only supporting primes requires at least two distinct primes: by Lebesgue it cannot be a nontrivial perfect power, and if prime it would exceed \(2r-1\), whereas every supporting prime other than r divides one of r−1 or 2r−1. Also r does not divide the gap. At most two of the four supporting primes \(P,Q,s,t\) are 1 modulo 4, since both \(X/2\equiv3\bmod4\) and \(X+1\equiv3\bmod4\) require a prime 3 modulo 4 on their disjoint supports. Hence at most one of the displayed factors can be supported entirely on support primes.

Suppose \(z\le j-2\). At least \(j-2\) factors must each contain a distinct external prime and exactly one factor must consume both support primes 1 modulo 4. All external primes would be consumed by those layers. The remaining factors \(Z-1,Z+1\) must each be pure powers of the two remaining support primes, both 3 modulo 4. If w≥2 then \(Z+1\equiv1\bmod4\) would be a square, already excluded. Thus w=1. Now \(Z-1\equiv1\bmod4\) would be square. That is \(W^2+1=2r^\eta\).
* If \(\eta=1\), \(Z-1=Y+1\) is not a pure prime power because it has two center primes.
* If \(\eta>2\), Cohn's cited lemma rules out r≥61.
* If \(\eta=2\), then \(v=g,\ a=2g+1\), so \(E=|v+1-a|=g\) is a power of 2. PR 214 excludes it.

All cases contradict the assumption, establishing (4) for pure powers of 2 too.

**Corollary: without any external prime, every b=1 survivor with odd a≥3 must have \(\gcd(v,a-1)=2\).** Indeed no external primes implies no external 5, so (3) forces \(\tau(g)\le3\), i.e. g=2 or 4. Equation (4) rules out g=4. More generally the lower bounds constrain the number of external primes by the divisor count and dyadic exponent of g.

## 4. In the remaining g=2 case, a pure gap factor cannot be a center prime power

Let \(g=2\), \(Z=2^w r^\eta\), so \(\gcd(w,\eta)=1\) and \(v=2w,\ a=2\eta+1\). Suppose one of \(Z-1,Z+1\) is a power \(p^c\) of a **supporting** prime. Both factors exceed \(2r-1\), as the only possible equality at \(Z-1\) is \(w=\eta=1\) (the forbidden resonance \(a=3,v=2\)). Thus c>1. Also c must be odd: \(Z+1\) is not square by section 3; if \(Z-1\) is square then w=1 and \(\eta=1,2\) by Cohn. These yield respectively the forbidden resonance or \(E=2\), already excluded. Hence \(c\ge3\) odd.

If \(Z-1=p^c\), then \(p^c+1=2^w r^\eta\). Bang–Zsigmondy for orders \(2d\) with \(d>1\) dividing c forces c prime and \(p+1\) a power of 2 (all such primitive primes must be r, distinct from prime divisors of \(p+1\)). The odd-c quotient is odd, so \(p+1=2^w\) exactly. Thus \(p=2^w-1\) is a Mersenne prime and \(w\ge2\). If p were a center prime, \(2r\equiv1\bmod p\) and \(Z\equiv1\bmod p\) give \(2^\eta Z\equiv2^w\equiv1\bmod p\), whence \(2^\eta\equiv1\bmod p\). The order of 2 modulo \(p=2^w-1\) is w (no smaller positive exponent can give 1 by size); contradiction to \(\gcd(w,\eta)=1\).

If \(Z+1=p^c\), the same primitive-divisor argument for \(p^c-1\) forces c prime and \(p-1=2^w\). Thus p is a Fermat prime. If p were center, \(2^\eta Z\equiv2^w\equiv-1\bmod p\) and \(Z\equiv-1\) again imply \(2^\eta\equiv1\bmod p\). The order of 2 modulo this Fermat prime is \(2w\) (w is a power of 2, and \(2^w=-1\)). This contradicts coprimality for w≥2. For w=1, p=3 and \(\eta\) must be even. Then
\[
 r^\eta=(3^c-1)/2
\]
is a square. The signed Ljunggren square theorem ([original Sats 1](https://msleziak.com/temp/Ljunggren.pdf#page=1)) forces c=5 and \(r^{\eta/2}=11\), contrary to r≥61.

**Thus every pure gap factor supported on a common prime is a left prime.** More precisely its base is Mersenne for \(Z-1\), or Fermat for \(Z+1\), with \(p+1=2^w\) or \(p-1=2^w\) respectively. No supporting center prime can by itself occupy either factor.

In the no-external-prime case both factors together have exactly four distinct support primes. Hence either both are two-prime products, or one is a pure left prime and the other contains the three remaining primes (both centers and the second left prime). In particular when 3 and 5 are both on the left, a pure factor would require \(p=3\) or 5 and \(w=2\), so \(v=4\). For all \(v>4\) in that subcase both gap factors must have exactly two distinct support primes. These are unbounded reductions, not exclusion of the remaining two-factor configurations.

## Scope

All conclusions are unconditional in m's size. They concern only the specified right-singleton rank-six branch (b=1, odd m). Cited classical results (Bang–Zsigmondy, Størmer/Cohn, Lebesgue) and earlier elementary reductions are written arguments, not claimed fully formalized in Lean. In particular the remaining no-external-prime case with odd a≥3, g=2, and the general external-prime branches are still open. The next target is g=2, where the actual gap splits into two coprime factors, together with the exact valuation comparison at 3 and 5 above.
