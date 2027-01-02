# Exactly one external prime: eliminate g=4 and all pure supporting base factors

We continue [PR 219](../right_single_one_external_five_gcd/README.md), [PR 220](../right_single_b1_one_five_pell_closure/README.md) and [PR 222–224](../right_single_odd_b_closure/README.md). Work under the preceding exact-six support, odd-m right-singleton reduction, with \(b=1\), \(r\equiv1\bmod4,\ r\ge61,\ a\ge3\) odd and one external prime \(p\ne5\). Both 3 and 5 belong to the common support. Set
\[
 g=\gcd(v,a-1),\quad v=gw,\quad a=g\eta+1,\quad Z=2^wr^\eta,\quad \gcd(w,\eta)=1.
\]
PR 219 already excludes \(g=2\ell\) for odd prime \(\ell\), so \(g=2\) or \(4\). We have \(E=g|w-\eta|>0\), not a power of 2. Write the two left odd primes \(P,Q\), and the center odd primes \(s,t\). Then
\[
 Z^g-1=mPQst,\quad X/2=rZ^g-1=P^cQ^d,\quad r-1=2^uP^eQ^f,
 \quad X+1=2rZ^g-1,\quad Y+1=2r-1.
\]
Every prime of \(Z^g-1\) is one of \(P,Q,s,t,p\), all five occurring. Both \(Z\pm1>2r-1\) and neither is square, by PR 215/219. At left primes \(Z\equiv2^w\); at center primes \(Z\equiv2^{w-\eta}\) (interpreting negative exponents in the prime field).

## 1. No pure supporting prime power in either base factor, for g=2 or 4

Suppose \(Z\pm1=L^k\) for a supporting prime L. The pure-factor theorem of PR 215/219 gives L left, \(k\ge3\) an odd prime dividing \(r-1\), and \(L=2^w-1\) for the minus factor or \(L=2^w+1\) for the plus factor. Thus k is itself one of the two left odd primes.

For the Mersenne case:
* If \(L>3\), w is odd prime and \(L\equiv1\bmod3,\ L\equiv1\) or \(2\bmod5\). The alternating quotient \(r^\eta=(L^k+1)/(L+1)\equiv k\bmod4\) forces \(k\equiv1\bmod4\). Hence \(r^\eta\equiv1\bmod3,5\) (the same holds if \(L=1\bmod5\)). If \(\eta\) even, [Ljunggren's signed-base square theorem](https://msleziak.com/temp/Ljunggren.pdf) applied to base \(-L\) excludes a square quotient for \(L>3,k\) odd. If \(\eta\) odd, r=1 modulo both 3 and 5, so both 3 and 5 are left primes, distinct from L, contradiction.
* If \(L=3\), w=2 and k=1 modulo4, so the other left prime is \(C=k\ne3\). It divides either \(Z+1=3^k+2\), giving \(C\mid5\) by Fermat, or (only for g=4) \(Z^2+1=(3^k+1)^2+1\), giving \(C\mid17\). The first gives \(r^\eta=61\) and \(Y+1=121\), one center prime. The second gives \(k=C=17,\ r^\eta=(3^{17}+1)/4\equiv1\bmod5\); w=2 implies \(\eta\) odd, so 5 is left, a third left prime. Impossible.

For the Fermat case:
* \(L=3,w=1\): if k=3 then \(r^\eta=13\). Otherwise the other left prime \(C=k\) divides \(Z-1=3^k-2\), giving \(C\mid1\), or (g=4) \(Z^2+1=(3^k-1)^2+1\), giving C=5. The latter gives \(r^\eta=121=11^2\), with excluded r=11.
* \(L=5,w=2\): \(\eta\) odd, \(k\equiv1\bmod4\), and \(r^\eta=(5^k-1)/4\equiv1\bmod3\). The other left prime is 3, hence k=5, but \(r^\eta=781=11\cdot71\).
* \(L\ge17\): w is a power of 2 divisible by 4 and \(\eta\) odd. Since \(L\equiv2\bmod3,5,\ k\equiv1\bmod4\), the ordinary quotient \(r^\eta=(L^k-1)/(L-1)\equiv1\bmod3,5\). Thus 3 and 5 and L would be three left primes.

This proves the claim without any bound on w, \(\eta\), r or m.

## 2. Eliminate g=4 when the external prime lies in the third factor

Assume g=4, and put \(F=Z^2+1\); the gap factors \(Z-1,Z+1,F\) are pairwise coprime. Every prime of F is 1 modulo4, and at most two of the four supporting primes are 1 modulo4 since both \(X/2\) and \(X+1\) are 3 modulo4.

If F contains p and at least one supporting prime, at most three supporting primes remain in the two nonempty base factors, and thus one is a pure supporting-prime power, excluded by Section 1. It remains in this case that F contains p alone (in fact F must be prime by [Lebesgue](https://www.numdam.org/item/NAM_1850_1_9__178_0/)). The four supporting primes are partitioned 2+2 among \(Z-1,Z+1\), since neither is a pure supporting power. We give the entire transfer of the four-support base-factor argument, using \(v=4w,\ a=4\eta+1\).

### 2.1. 5 left in the base factors

Here w even (5 divides \(Z\pm1\), \(r=1\bmod5\)), \(\eta\) odd. No center prime of residue 5 modulo8 in a base factor is possible (its 2-order has 2-part 4, while \(w-\eta\) odd). At least one center prime s is 7 modulo8, hence belongs to \(Z-1\) by its odd 2-order. A grouped partition with both center primes in minus and both left primes in plus is impossible: if 3 is left then \(Z=1\bmod3\) puts it in minus; if 3 is center then \(Z=-1\bmod3\) puts it in plus. Thus the split has one left and one center prime in each factor; the other center t=1 or 3 modulo8 lies in plus.

If 3 is center, t=3. If \(w=0\bmod4\) then \(Z-1=5^\alpha s^\beta\), \(Z+1=C^\gamma 3^\delta\) where C is the other left prime. The former residue 7 forces \(\alpha\) even, \(\beta\) odd. The X exponent at s is odd and Y even (center residues 7,3), so s decreases, and 3 grows, with \(\delta\) its even Y exponent. The plus residue 1 then forces \(C^\gamma=1\bmod8\); nonsquareness gives \(\gamma\) odd hence C=1 modulo8. Left residues 5,1 cannot generate \(X/2=7\bmod8\). If \(w=2\bmod4\) then \(Z+1=5^\alpha3^\delta\), a square when w≥6 (residue 1); for w=2 the other left C divides \(Z-1\equiv3\bmod C\), giving C=3, impossible.

If 3 is left, the split is
\[
 Z-1=3^\gamma s^\beta,\quad Z+1=5^\alpha t^\delta,\quad w=2\bmod4 .
\]
For w≥6, residue 1 of plus and nonsquareness force \(t=1\bmod8,\alpha\) even, \(\delta\) odd. Minus residue 7 forces \(\gamma\) even, \(\beta\) odd. Hence s decreases, t grows with Y exponent \(\delta\). Reducing plus modulo3 gives \(t^\delta=2\bmod3\). But \(Y+1=s^{\rm even}t^\delta\equiv2\bmod3\), contrary to r=1 modulo3.

For w=2, v=8 and a=4η+1. Minus residue 3 gives \(\gamma\) odd, \(\beta\) even. The center X exponent at s odd and Y exponent even imply s grows, so \(\beta\) is its Y exponent. Since \(Z-1>Y+1\), \(3^\gamma\) exceeds the other positive prime power in Y+1 and \(\gamma>1\).
Write \(X/2=3^c5^d,\ r-1=2^u3^e5^f\). If c≠e, PR 215's exact left valuation (2) gives \(\gamma=1+\nu_3(v)=1\), contradiction. Therefore c=e, and \(3^c\mid2^8-1=255\) gives c=e=1. Since \(X/2>(r-1)/2^u\), d>f; the same valuation formula at 5 gives f=1. Thus \(r=15\cdot2^u+1\) and d odd, since \(X/2=7\bmod8\). Modulo9:
\[
 2^8r^a-1\equiv3+6a2^u\equiv6,\qquad
 Z-1=4r^\eta-1\equiv3+6\eta2^u\equiv0.
\]
They give \(a2^u=2\bmod3,\ \eta2^u=1\bmod3\); using \(a=4\eta+1\) gives \(2^u=1\bmod3\), i.e. u even. The left halves now have common squareclass 15, with \(r-1=15 B^2,\ r Z^4-1=15 U^2\). The even coordinate \(Z^2\) contradicts the fully Lean-formalized minus Pell descent of PR 220. This finishes 5 left.

### 2.2. 5 center in the base factors

Here w−η even, so w,η odd. w=1 is impossible because each left prime divides a base factor and would then divide either \(2-1\) or \(2+1\), so both left primes would equal 3. Thus w≥3. The other center prime s is 3 or 7 modulo8 and belongs to minus (its 2-order's 2-part is at most 2).

If 3 is left, it belongs to plus. If 5 is there too, plus is supported only on 3,5 and is square (residue 1 modulo8). Otherwise both center primes are in minus. If s=3 modulo8, both X center exponents odd and Y even, so the gap factor consisting of both centers is at most Y+1, impossible. If s=7 modulo8, its X exponent odd and Y even, so its gap exponent is at most its Y exponent. Since minus exceeds Y+1, the 5 gap valuation must exceed its Y valuation; then its X and Y exponents agree. Consequently s grows in X, so its gap exponent equals its even Y exponent. The minus product of this even s-power and any 5-power cannot be 7 modulo8. Thus 3 is not left.

Now both centers are 3,5. Their exponents are odd in X and even in Y. If both lie in minus, the factor is at most \(Y+1\), impossible. Hence
\[
 Z-1=3^\beta P^\alpha,\qquad Z+1=5^\delta Q^\gamma
\]
with P,Q left. Since w odd, P=1 or 7 modulo8 and Q=1 or 3 modulo8. The residues 7 and 1 of the base factors force \(\beta,\delta\) even, \(P=7\bmod8,\alpha\) odd, and (using nonsquareness) \(Q=1\bmod8,\gamma\) odd. The even valuations at the center primes equal their Y exponents. Put \(A=3^{\beta/2},B=5^{\delta/2},W=AB\), so \(r=(W^2+1)/2\); each left power \(P^e,Q^f\) divides one of the factors \(W-1,W+1\), since their gcd is 2. In particular both powers are at most \(W+1\).

If \(\eta\ge3\), then \(Z\ge (W^2+1)^3\), whereas \(\alpha\le e\) would give \(Z-1=A^2P^\alpha\le W^2(W+1)\), and \(\gamma\le f\) would give the same bound on plus. Both are impossible.
If \(\eta=1\), put \(K=2^{w-1}>1\). Since \(Z=K(W^2+1)\), divisibility by A² and B² yields \(K\ge A^2+1,\ K\ge B^2-1\), respectively. Thus
\[
 Z-1\ge(A^2+1)(W^2+1)-1>A^2(W+1),\quad
 Z+1\ge(B^2-1)(W^2+1)+1>B^2(W+1),
\]
where \(A\ge3,\ B\ge5,\ W\ge15\). Again \(\alpha>e,\gamma>f\). These strict gap valuations force the X valuations at both left primes to equal the Y valuations, since unequal valuations have minimum as gap valuation. This contradicts \(X/2>(r-1)/2^u\). This ends the case when p is in F.

## 3. Eliminate g=4 when the external prime lies in a base factor

Now F has only supporting primes. It cannot be a prime power: F exceeds all supporting primes (they divide \(r-1\) or \(2r-1\)), and Lebesgue excludes a proper power. Thus it has exactly two distinct supporting primes, both 1 modulo4. They exhaust the possible supporting primes of that residue, so one is left and one center and one is 5. The other two supporting primes (one left P, one center s) are 3 modulo4 and occur among the base factors together with p. By Section 1, the 1+2 partition must have the pure external prime power in one base factor and the grouped product \(P^\alpha s^\beta\) in the other. The argument below permits any multiplicity of p.

### 3.1. 5 left in F

Write \(F=5^\gamma t^\delta\), with t center 1 modulo4. Since \(Z^2=-1\bmod5\) and \(r=1\bmod5\), w odd.

If w≥3 and 3 left, P=3 and \(Z=-1\bmod3\) places the grouped factor in plus. Its residue 1 and nonsquareness force s=3 modulo8 and \(\alpha,\beta\) odd (s=7 would require both even). For the center X residue 7 this forces t=5 modulo8, with both X center exponents odd and both Y even. The odd gap exponent at s forces s to decrease and t to grow, hence \(\delta\) even. Since F=1 modulo8, \(\gamma\) even too; F would be square.

If w≥3 and 3 center, s=3 and t=5 modulo8 by the same center residues. Since \(Z^2=-1\bmod t\) and the 2-order of t has 2-part 4, \(w-\eta\) odd; thus \(\eta\) even. Then \(Z=-1\bmod3\) and grouped plus has residue 1. It forces P=3 modulo8, \(\alpha,\beta\) odd, and as before s decreases and t grows, \(\delta,\gamma\) even, impossible.

If w=1, the left prime P in a base factor must be 3 (r=1 modulo P, hence \(Z=2\bmod P\)). Grouped plus is \(3^\alpha s^\beta\), while F has 5 left, t center. Here v=4, a=4η+1 and η≥3 since E=4|1−η| is nonzero, not a power of two. Whether s is 3 or 7 modulo8, with t=1 or 5 modulo8, the center residue 7 at X and 1 at Y require s exponent odd at X and even at Y. Thus \(s^\beta\le Y+1\). As
\[
 Z+1=2r^\eta+1>(r-1)(2r-1),
\]
we have \(\alpha>e\) for the Y exponent e at 3. Hence c=e=1 by the valuation comparison and \(3^c\mid2^4-1=15\). Then d>f and f=1 by PR 215's exact valuation at 5. As in 2.1, \(r=15\cdot2^u+1,\ d\) odd. Modulo9:
\[
 16r^a-1\equiv6+6a2^u\equiv6,\qquad
 Z+1\equiv3+3\eta2^u\equiv0
\]
(the latter since \(\alpha>1\)). Thus \(3\mid a,\ \eta2^u=2\bmod3\). As \(a=4\eta+1\), \(\eta=2\bmod3\), hence u even. The common left squareclass 15 contradicts the same Pell descent.

### 3.2. 5 center in F

Write \(F=Q^\gamma5^\delta\) with Q left 1 modulo4. Its order-4 condition at 5 forces w−η odd. At Q, \(2^{2w}=-1\bmod Q\). Thus w=1 would give Q=5, impossible (5 center), and w=2 gives Q=17.

If 3 is center, s=3, and \(Z=-1\bmod3\) places grouped product \(P^\alpha3^\beta\) in plus. For w≥3, plus residue 1 and nonsquareness force P=3 modulo8, \(\alpha,\beta\) odd. The odd gap at 3 forces 3 to decrease and 5 to grow with even \(\delta\); F=1 modulo8 then forces \(Q^\gamma=1\bmod8\). F cannot be square, so \(\gamma\) odd and Q=1 modulo8. Left residues 3,1 cannot yield 7. If w=2, the plus residue 5 forces P=7 modulo8, \(\alpha,\beta\) odd. Again 3 decreases, 5 grows, so both center gap powers \(3^\beta,5^\delta\) are at most \(Y+1\). Here η odd, η=1 is excluded by E=4. Thus η≥3 and both \(Z+1\) and F exceed \((r-1)(2r-1)\). The grouped-plus relation forces \(\alpha>e\), F forces \(\gamma>f\). The two strict left gap valuations are impossible as above.

If 3 is left, P=3. For w=2, Q=17 and residues 3,1 cannot produce 7. For w≥3 odd, the grouped factor is plus, and residue 1 plus nonsquareness force s=3 modulo8 and both \(\alpha,\beta\) odd. For w≥4 even, it is minus, and residue 7 forces s=7 modulo8, \(\alpha\) even and \(\beta\) odd. In both cases the odd gap exponent at s makes s decrease, because X has odd exponent there and Y even. Hence 5 grows with even \(\delta\), and \(F\equiv1\bmod8\) plus nonsquareness give Q=1 modulo8. Again left residues 3,1 cannot produce 7.

All cases of g=4 have been excluded.

## 4. In g=2 a pure external base factor must be prime

Section 1 already excludes every pure supporting factor. If \(Z\pm1=p^k\) is a pure external factor with k>1, the existing nonsquare exclusion makes k odd; applying the same Bang–Zsigmondy argument as for a supporting pure factor gives k an odd prime and \(p=2^w-1\) (minus) or \(p=2^w+1\) (plus). In the minus case p>3, w odd, and the quotient argument of Section 1 forces η odd and \(r=1\bmod3,5\). Then 5 is left and \(4\mid v=2w\), contradicting odd w. In the plus case p≥17, w a multiple of 4 and η odd. Since \(r^\eta=(p^k-1)/(p-1)\equiv1\bmod p\) and the multiplicative group modulo the Fermat prime p has order \(p-1=2^w\), odd η implies \(r=1\bmod p\). This would make p a supporting left prime. Contradiction.

## Conclusion

For the rank-six odd-m right-singleton branch with exactly one external prime distinct from 5, **g=2 is necessary**. The two base gap factors have either the 2+3 prime partition, with the external prime in the three- or two-prime factor, or the 1+4 partition, where the singleton factor is the external prime itself (not a proper power).

The proof uses the prior reductions, primitive divisors, signed Ljunggren, Lebesgue, and the Pell descent checked in PR 220. The additional residue and size contradictions have isolated Lean checks. Neither the remaining g=2 cases nor #850 are claimed solved.
