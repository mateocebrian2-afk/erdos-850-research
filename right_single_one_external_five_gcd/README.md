# Right singleton b=1 with exactly one external prime: reduce the gap exponent, and restrict external 5

Continuation of [PR 217](../right_single_b1_no_external_center_growth/README.md).
In the six-support right-singleton pattern with odd m and b=1, assume **exactly one distinct external prime** (it may have arbitrary multiplicity). Prior PR 214/215 give \(a\ge3\) odd, v even, and \(E=|v+1-a|>0\) not a power of two. For \(g=\gcd(v,a-1)\) write \(v=gw,\ a=g\eta+1,\ \gcd(w,\eta)=1,\ Z=2^w r^\eta\). Then
\[
 Z^g-1=mPQst,\qquad
 X/2=rZ^g-1,\quad X+1=2rZ^g-1,\quad
 Y/2=r-1,\quad Y+1=2r-1.
\]
We have \(r\equiv1\bmod4,\ r\ge61,\ w,\eta\ge1\), and \(\omega(Z^g-1)=5\) exactly. Every supporting prime at the left satisfies \(Z\equiv2^w\bmod p\), and every center prime \(Z\equiv2^{w-\eta}\bmod q\) (use inverses if necessary). In particular no supporting prime with residue 7 modulo 8 can have even order for Z. The general left divisibility \(PQ\mid2^v-1\) excludes v=2; if 5 is external it excludes v=4 as well.

The primitive divisor budget and PR 215's dyadic budget imply \(g=2,4,2\ell\) for an odd prime \(\ell\). Indeed \(\tau(g)\le5\) and \(\nu_2(g)\le2\). The prime 3 is always supported, and 5 divides the gap for odd a (it is either supported or external). 

We will use two earlier exact facts:
1. \(Z+1\) cannot be square by PR 215. For w=1 and \(\eta\) odd, \(Z-1\) is not square: \(\eta=1\) is the resonance, \(\eta>1\) is excluded by Størmer/Cohn. For g=4 or 2, **neither** factor is square also when \(\eta\) even (Cohn excludes \(\eta>2\), and \(w=1,\eta=2\) gives \(E=g\), a power of two).
2. In g=2 or 4, every pure \(Z\pm1=p^c\) with p a **supporting** prime has odd prime c≥3, p at the left, and \(p=2^w-1\) or \(2^w+1\) respectively; \(c\mid r-1\). This is the proof of PR 215 section 4 verbatim: both factors exceed \(2r-1\) except the excluded resonance, neither is square, \(\gcd(w,\eta)=1\), and a primitive prime r of \(p^c\pm1\) has order \(2c\) or c. If p is the Mersenne or Fermat prime with \(w\ge2\), then \(r^\eta=(p^c\pm1)/(p\pm1)\equiv c\bmod4\) (use alternating signs in the plus case), so \(c\equiv1\bmod4\). For the plus-factor/Mersenne orientation, if p≡3 mod4 the terms of the alternating sum are all 1 modulo 4; for the Fermat orientation p≡1 and the ordinary sum also has every term 1.

## 1. Exclude g=2ℓ for *either* location of the external prime

Here the order-1 and order-2 factors \(Z-1,Z+1\) together contain both 3 and 5 (neither prime's order divides \(2\ell\) except possibly 1 or 2). They cannot both be pure powers: they would have to be powers of 3 and 5, which differ by 2 only in the cases excluded in PR 215 section 3 (Z=4 or 26; for \(w\ge3\), the residue 7 of \(Z-1\) already prevents purity). Thus they contain exactly three distinct primes, namely 3, 5 and a prime N. The primitive quotients
\[
 F_-=\frac{Z^\ell-1}{Z-1},\qquad F_+=\frac{Z^\ell+1}{Z+1}
\]
contain exactly one respective primitive prime K,H of order \(\ell,2\ell\), different from 3,5,N. Each quotient can also contain \(\ell\) to valuation one if \(\ell\mid Z-1\) or \(\ell\mid Z+1\), respectively (LTE; the quotient gcd with its base factor divides \(\ell\)). This is the only possible overlap. A non-overlapping quotient is a pure prime power with odd exponent by the signed Ljunggren square theorem, [Sats 1, pp.17–18](https://msleziak.com/temp/Ljunggren.pdf#page=1), since \(Z\ge122\).

### w≥3

Here \(F_-,F_+\equiv1\bmod8\), and \(Z+1\equiv1\bmod8\). The prime N **must lie in \(Z+1\)**: otherwise that factor is supported only on a subset of 3,5, so residue 1 forces every exponent even, contradicting non-squareness. In particular a supporting N cannot be 7 modulo 8, since such a prime's 2-order is odd and Z is a power of 2 modulo it.

If 5 is external, 3 is left and the center residues are 1 and 7 or both 7, by the nonsquare Y-center modulo 5 and PR 209. Thus the other left prime C (not 3 or 5) must be 5 or 7 modulo 8 to generate \(X/2\equiv7\). The remaining support primes cannot be 3 or 5 modulo 8 at the center.
- Without overlap, K,H are both 1 modulo 8, so C would have to be N; neither center could generate residue 7.
- Overlap \(\ell=3\): the shared primitive prime has residue 3, the other 1. Neither can be C; both would be center, impossible.
- Overlap \(\ell=5\): the shared primitive prime has residue 5, other 1. It must be C, so N is a center residue-7 prime to get 7 at X+1, forbidden in Z+1.
- Overlap \(\ell=N\): the shared quotient is the **plus** quotient, whose primitive prime H satisfies \(N H^e\equiv1\bmod8\). If N=1 modulo 8, the remaining nonshared K is also 1, so only H could be C5/7 and the center pair would be 1,1. If N=3 or 5, then e odd and H has the same residue; again C5/7 and center1/7 assignments are impossible (for N=5, one residue-5 prime would need to be center). If N=7, it is necessarily a supporting prime (the external prime is 5), contrary to its location in Z+1.

If 5 is supporting, no supporting residue-7 prime can occur in the following count. Without overlap K,H both have residue 1. For overlap \(\ell=3,5\) the shared primitive has residue 3 or 5, the other 1. For overlap \(\ell=N\), the shared primitive H is in the plus quotient, so if supporting cannot be 7 modulo 8 (even order for Z), and N if supporting cannot be 7 either. K≡1. This exhausts supporting primes other than actual 3,5. But **both** left and center must generate residue 7 modulo 8. Without any supporting residue-7 prime each pair therefore requires residues 3 and 5. This is impossible: if 5 is on the left then \(4\mid v=2\ell w\), w even, η odd, and no center residue-5 prime can divide the gap (Z=2^{w-\eta} there has order with 2-part 4, not dividing g). If 5 is center then \(w-\eta\) even and coprimality forces both odd, and no left residue-5 prime can divide the gap (Z=2^w there has order with 2-part 4). This proves the contradiction for all w≥3.

### w=2

Here \(Z\equiv4\bmod8\), so both primitive quotients are 5 modulo 8.
If 5 is external, \(r\bmod5\) is 2 or 4 (the right endpoints of triples avoiding 0 lie in {3,4}). As η odd, \(Z=4r^\eta\) must be ±1 modulo 5, forcing r=4 modulo 5 and Z=1 modulo 5. Also r=1 modulo 3 since 3 is left, so both 3 and 5 lie in Z−1. Thus \(Z+1=N^c\equiv5\bmod8\) forces supporting left N≡5 modulo 8 (not center). But \(N\mid4r^\eta+1\) and \(r\equiv1\bmod N\) give N=5, impossible.

If 5 is supported, it cannot be center since \(w-\eta\) is odd and its center order would have 2-part 4. Thus it is left. Without overlap both primitive primes are 5 modulo 8 by Ljunggren, and both must be external: a center residue-5 order would have 2-part 4, and a second residue-5 left prime cannot generate 7 with actual 5. Contradiction. With overlap the nonshared primitive is external for the same reason, so N and the shared primitive are supporting. If 3 is left then 3 is in Z−1 and 5 in Z+1. One of these factors is pure 3 or pure 5 (N can belong to only one). A pure supporting factor has odd exponent c≥3, as neither factor is square; primitive divisors then force \(c\) prime and \(c\mid r-1\), so c is 3 or 5, and comparing mod4 the quotient \(r^\eta=(p^c\pm1)/(p\pm1)\equiv c\bmod4\) forces c=5. The minus pure factor gives \(r^\eta=61\), with Y+1=121 not two primes; the plus pure factor gives \(r^\eta=781=11\cdot71\), impossible. If 3 is center, both 3 and 5 are in Z+1, so \(Z-1=N^c\equiv3\bmod8\) forces \(N\equiv3\bmod8\). It cannot be the second center prime (3 already at center, which requires companion residue 5 or 7). Thus N left ⇒ \(N\mid4r^\eta-1\) ⇒ N=3, impossible.

### w=1

In both cases η is odd. If 5 is external this follows from \(Z=2r^\eta\equiv\pm1\bmod5\), which forces r=2 modulo 5 and η odd; if 5 is supported it cannot be left (\(4\nmid v=2\ell\)), so center order divisibility forces \(1-\eta\) even. The resonance excludes η=1; Størmer rules out a square \(Z-1=2r^\eta-1\). The primitive quotients are respectively 7,3 modulo 8 since \(Z\equiv2\).

If 5 external, 3 is left and hence lies in Z+1. The extra base prime N cannot be the second left prime C: for any left prime in \(Z\pm1\), \(Z\equiv2\) implies it must be 3. Thus N is center and C is one of K,H. The plus primitive H cannot be C: C5 has 2-order of 2-part 4, C7 has odd order, neither equals \(2\ell\). Thus C=K; H is center, necessarily residue 1 (residue7 gives odd order for Z). The other center N must then be residue7 and lies in Z−1. So Z−1 is supported on N and possibly 5, and residue 1 forces all its exponents even, impossible.

If 5 supported, it is center. If 3 is center as well, Z≡1 modulo 3 and 3 lies in Z−1. If 5 also lies there, then Z−1 must be pure powers of 3 and 5 (the third base prime N must be in plus), both exponents even. If 5 lies in plus, then N must be in plus too, because a pure 5 power cannot have residue 3 modulo 8. Then Z−1 is pure 3 with even exponent. Both contradictions. If 3 is left then it lies in plus, the other left prime C cannot be base N and must be K or H, as before. H cannot be C. Nor can H be the center companion t (necessarily 3 or 7 modulo 8) since \(Z=2^{1-\eta}\bmod t\) is an even power of 2 and its order is odd for either residue. Thus H is external and N is the center companion, which likewise has odd order for Z and lies in minus. Hence Z−1 contains only N and possibly 5; independent residues 3/7 and 5 force both exponents even to generate 1, again impossible.

**Theorem 1: irrespective of whether the unique external prime is 5, \(g=2\ell\) with \(\ell\) odd prime is impossible.**

## 2. For external 5, exclude g=4 too

There are exactly five distinct primes \(3,C,s,t,5\) in
\[
 Z^4-1=(Z-1)(Z+1)(Z^2+1).
\]
Here r≡1 mod3, r∈{2,4} mod5, C≡5 or7 mod8, and s,t are 1/7 with at least one 7. The sum-square factor has ≥2 distinct primes (Lebesgue's square-plus-one theorem, and a prime equal to \(Z^2+1>2r-1,5\) cannot be a supporting prime or the external 5). All its primes are 1 modulo 4, so the possible primes there are 5, the left C (necessarily C≡5 mod8 if present), and at most one center t, of residue 1. If C occurs in it, \(2^{2w}\equiv-1\bmod C\), hence w odd by the 2-order of C; and w=1 would give C|5, impossible.

If 5 is not there, the sum-square factor consists of C and t. Hence w odd≥3, 3 belongs to Z+1, and its primes are among 3,5,s. Z+1 has at most two of these (Z−1>1); all combinations containing 3 generate residue 1 modulo 8 only with exponents even, contradiction to nonsquareness.

If 5 is there:
* If C but no center is there, then w odd≥3, the base factors use 3,s,t, with 3 in Z+1. They have a pure factor. If Z+1 is pure 3 it is square by residue 1; otherwise the pure factor would be a center prime power, excluded by the pure-factor result at the start. If all three were in one factor the other is empty, impossible.
* If t but not C is there, the base factors use 3,C,s and some factor is pure. By the same pure-factor result its prime p is left. For \(p=2^w-1\), if p=3 then c≡1 modulo 4, c prime dividing r−1 hence c=C. Because C is in the other base factor, Fermat gives \(C\mid p^c+2\) and hence \(C\mid5\), impossible. If p>3 then w is odd prime, p≡1 or2 modulo 5, and \(c\equiv1\bmod4\), so
\[
 r^\eta=(p^c+1)/(p+1)\equiv1\bmod5.
\]
Since r=2 or4 modulo 5, η is even, contrary to signed Ljunggren (a negative-base square repunit). For \(p=2^w+1\), p=3 would give c=3 (otherwise c=C divides \(p^c-2\), hence 1), then r=13. The case p=5 is excluded externally. For p≥17, w a multiple of 4 and η odd, p≡2 modulo5, c≡1 modulo4, so \(r^\eta=(p^c-1)/(p-1)\equiv1\bmod5\), impossible for r=2 or4 and η odd.
* If 5,C,t are all there, the two base factors are pure 3 and s, contradicting the pure center factor exclusion.

**Theorem 2: with exactly one external prime, equal to 5, g=2.**

## 3. For external 5 and g=2: force r≡2 (mod 5), w,η odd, external valuation even, and center growth

Here \(v=2w,\ a=2\eta+1,\ \gcd(w,\eta)=1\), \(Z^2-1=m3Cst\). The left support is 3,C (r≡1 modulo3), centers s,t residues 1 and 7 or both7, r≡2 or4 modulo5. Since \(Z\equiv\pm1\bmod5\), if r=2 then w,η have the same parity and both are odd; if r=4 then w even, η odd. Thus η always odd and w≥3 by the left divisibility \(3C\mid2^v-1\).

Neither base factor can be a pure power of 5 (Z−1≡7 modulo8, while a pure 5-power for Z+1≡1 would be square). Neither can be a pure supporting-prime power: the pure-factor result at the start forces p left and p Mersenne or Fermat. In the Mersenne case p>3 (w≥3) is 1 or2 modulo5, c≡1 modulo4, so \(p^c+2\not\equiv0\bmod5\), contrary to 5 dividing the gap. In the Fermat case, w≥3 implies p≥17, w divisible4, η odd, p≡2 modulo5 and c≡1 modulo4, hence \(r^\eta=(p^c-1)/(p-1)\equiv1\bmod5\), impossible. Therefore the partition is 2+3.

There is at least one center prime s≡7, necessarily in \(Z-1\). If w even, then r≡4, and 3 belongs to \(Z-1\). Also C≡5 or7 (left product with 3 generates 7). C7 must be in minus; C5 has 2-order with 2-part 4, so lies in minus for \(4\mid w\), plus for \(w\equiv2\bmod4\). The external 5 lies in plus for \(4\mid w\), minus for \(w\equiv2\bmod4\) since \(r^\eta\equiv-1\bmod5\). Thus at most one of C and 5 can be in \(Z+1\); 3 and s are in minus. The other center t must be in plus with residue 1 (else plus empty or a single pure power of a residue-5 prime). By the exclusion of pure factors, plus contains t and exactly one of C,5; residue 1 of Z+1 modulo8 forces the residue-5 exponent even and the t exponent δ odd (otherwise square). At modulo3, \(Z+1\equiv2\bmod3\), and the even exponent of 5 or C contributes 1, so \(t^\delta\equiv2\), t≡2 modulo3. But \(Y+1\equiv1\bmod3\); its exponent at s is even and its exponent at t is odd (Y+1 nonsquare). This gives \(Y+1\equiv2\bmod3\), contradiction. Therefore w odd, **r≡2 modulo5 and η odd**.

Now C cannot be residue5, since w odd would preserve its 2-order's 2-part 4 in Z, impossible for g=2. Thus C≡7, in minus. The plus factor contains 3 and must contain the second center prime t, of residue1 (otherwise it is composed solely of 3 or 3,5, both exponents even for residue 1; square). Write its exponents as γ at 3 and δ at t, and write α at C and β at s in minus. By reducing both factors modulo8, regardless of which contains 5,
\[
 \gamma\text{ even},\quad \delta\text{ odd},\quad
 \alpha+\beta\text{ odd},\quad k=\nu_5(m)\text{ even}.
\]
Indeed in plus the residues 3,1, possibly5 force the exponent of 3 and any 5 even, hence δ odd to avoid square; in minus residues7,7, possibly5 force parity sum odd and any 5 exponent even.

**If 5 is in plus**, then \(Z-1=C^\alpha s^\beta\), with \(Z\equiv-1\bmod5\). The left exponents in X satisfy c even and d odd. Since the X odd left part is \(r-1\equiv1\bmod5\) (5 external and starts congruent), C is a quadratic residue modulo5. Thus \(Z-1\equiv3\bmod5\) requires β odd, and α even. The center exponent at s is odd in X and even in Y, so β odd forces s to decrease, and t to grow (\(\delta\) is its Y exponent). On the left, the odd X exponent d at C and even gap exponent α force C to grow and \(\alpha=f\) even in Y. Since C≡7 modulo8, the Y odd left part 3 modulo4 forces e odd. The even X exponent c at 3 and even gap exponent γ then force 3 to decrease, \(\gamma=c<e\). Hence \(Z-1=C^f s^\beta\le(r-1)(2r-1)\), which forces η=1 (η odd and Z≥8r^\eta). Thus a=3. Because 3 decreases, \(r-1\) is divisible by \(3^e\) with \(e>\gamma\); from \(3^\gamma\) being the exact 3-valuation of \(Z+1=2^w r+1\), we get \(\gamma=\nu_3(2^w+1)=1+\nu_3(w)\). As γ even, \(3\mid w\). Thus \(\gcd(v,a)=3\), whose left 3 pure power base in PR 215 forces \(v/3=2\) (even and cannot be ≥4 modulo8). So w=3, a=3, E=4, forbidden. Therefore **5 lies in minus**.

Now \(Z-1=5^k C^\alpha s^\beta,\ Z+1=3^\gamma t^\delta\). If β were odd, the same parity reasoning forces C and t to grow and 3 and s to decrease. This time \(Z+1=3^c t^j\le(r-1)(2r-1)\), again η=1 and the same exact valuation contradiction \(w=3,E=4\). Hence β is even, α odd, and the center exponent of s grows.

**Theorem 3: In the b=1 branch with exactly one external prime 5, every survivor has**
\[
 \boxed{
 \begin{gathered}
 g=2,\quad w,\eta\text{ odd},\quad r\equiv2\bmod5,\quad C\equiv7,\ s\equiv7,\ t\equiv1\bmod8,\\
 Z-1=5^{2k_0}C^\alpha s^{2h_0},\quad Z+1=3^{2c_0} t^\delta,\\
 \alpha,\delta\text{ odd},\ h_0,c_0,k_0\ge1,\quad s\text{ has a strictly larger exponent in X than Y}.
 \end{gathered}
 }
\]
In particular \(\nu_5(m)=2k_0\ge2\), and \(w+\eta\equiv0\bmod4\). The external prime 5 cannot enter the plus factor and cannot have odd multiplicity. For η≥3 the factor without 5, \(Z+1\), exceeds \((r-1)(2r-1)\), so at least one of its two supporting primes (3,t) must have **unchanged exponent in X and Y** and larger gap valuation; otherwise gap valuations would each be at most their Y exponents. This is a further precise restriction for the next attack.

Scope: this concerns only b=1, odd-m right singleton at rank six, not the previously open external-5 branches with other b or left singleton. The displayed survivors have not been excluded. Classical Zsigmondy, signed Ljunggren, Størmer/Cohn, Lebesgue and earlier reductions are written arguments; selected arithmetic and residue checks follow in Lean.
