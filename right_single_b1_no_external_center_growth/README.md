# Right singleton b=1 without external gap primes: only simultaneous 3,5 center growth survives

Continuation of [PR 215](../right_single_b1_odd_exponent_gcd/README.md). Work with the rank-six, odd-m right-singleton pattern \(b=1,\ a\ge3\) odd, \(r\equiv1\bmod4,\ r\ge61\), \(u,v\ge2\). Assume **no prime outside the common radical divides the gap**, so 3 and 5 are supporting (PR 209/214). PR 211/214 exclude a=b=1 with no external primes, and PR 215 gives \(\gcd(v,a-1)=2\). Write
\[
 v=2w,\quad a=2\eta+1,\quad \gcd(w,\eta)=1,\quad Z=2^w r^\eta,\quad
 (Z-1)(Z+1)=mPQst.
\]
There are exactly four distinct primes in this product: two left \(P,Q\) and two center \(s,t\). Here r cannot divide it (a≥3). Also
\[
 X/2=rZ^2-1,\quad X+1=2rZ^2-1,\quad Y/2=r-1,\quad Y+1=2r-1.
\]
Both \(Z-1,Z+1\) exceed \(2r-1\): equality for the smaller factor would force \(w=\eta=1\), forbidden resonance. By PR 215 neither is a square: for \(Z-1\) the only potential cases from Cohn's lemma are \(w=1,\eta=1,2\), giving the excluded resonance or \(E=2\). Below all reductions are unbounded in m.

## 1. No pure gap factor (1+3 partition)

By PR 215 section 4, a pure gap factor \(Z\pm1=p^c\) must use a **left prime**, \(c\ge3\) odd prime, and the base p is Mersenne or Fermat respectively. In either case the odd primitive divisor r of \(p^c\pm1\) has order \(2c\) or c, hence \(c\mid r-1\). So **the exponent prime c itself is a left supporting prime**. If \(c\ne p\), it cannot divide the pure factor and must divide the other factor, hence \(c\mid p+2\) in the minus-factor case or \(c\mid p-2\) in the plus-factor case, by Fermat's little theorem.

* \(Z-1=p^c\): \(p=2^w-1\equiv3\bmod4\), \(w\ge2\).
  \(r^\eta=(p^c+1)/(p+1)\equiv c\bmod4\), hence \(c\equiv1\bmod4\). If \(p>3\), w is an odd prime (a composite exponent makes \(2^w-1\) composite), so \(p\equiv1\) or 2 modulo 5. But then \(p^c+2\equiv3\) or 4 modulo 5, and 5 divides neither gap factor, contradiction. If p=3 then c≠3 and \(c\mid p+2=5\) forces c=5. This gives \(r^\eta=(3^5+1)/4=61\), hence r=61, \(\eta=1\); \(Y+1=121\) has only one support prime.
* \(Z+1=p^c\): \(p=2^w+1\).
  If p=3 (w=1), then \(c\ne p\) would force \(c\mid1\); hence c=3, \(r^\eta=(3^3-1)/2=13\), impossible.
  If p=5 (w=2), \(r^\eta=(p^c-1)/(p-1)\equiv c\bmod4\) forces \(c\equiv1\bmod4\). The alternative \(c\ne p\) implies \(c\mid3\), impossible. For c=5 the quotient is 781=11·71, not a prime power.
  For p≥17, w is a power of 2 divisible by 4, so p≡2 modulo both 3 and 5. As w even, \(\eta\) is odd by coprimality. Again \(c\equiv1\bmod4\) from the geometric quotient modulo 4. The quotient \(r^\eta\) is 1 modulo 3 (alternating sum) and 1 modulo 5 (since \(2^c\equiv2\bmod5\)). Thus r≡1 modulo both 3 and 5, making 3,5,p three distinct left supporting primes, impossible.

Hence both factors \(Z-1,Z+1\) have exactly two supporting primes.

## 2. Center order sign; exclude grouped pairs

A center prime q has \(2r\equiv1\bmod q\), whereas a left prime p has \(r\equiv1\bmod p\). Therefore
\[
 Z\equiv2^w\bmod p,\qquad
 Z\equiv2^{w-\eta}\bmod q
\]
(the latter with inverses if w<η). In particular center primes divide \(2^E-1\) for \(E=2|w-\eta|\). A center prime whose 2-order divides E/2 is in \(Z-1\); otherwise it is in \(Z+1\). The sign test follows because \(2^{w-\eta}\) is 1 or −1 there, and the only element of order 2 in a prime field is −1. A prime 7 modulo 8 has odd 2-order; a prime 5 modulo 8 has 2-order divisible by 4 (quadratic supplementary law and Euler criterion). A prime 3 modulo 8 has order of 2 with exactly one factor of 2.

Suppose the two left primes are in one gap factor and the two center primes in the other (a grouped pair). Two useful observations:
1. If the center factor is larger than \(Y+1\), some center gap exponent exceeds its Y exponent. At that prime the X exponent equals the Y exponent, since the valuation of their difference is the smaller one when unequal. The other center exponent must grow because \(X+1>Y+1\).
2. If the center contains 3 or 5, Y+1 is square (its two residues modulo 8 are independent and their exponents in Y are even). In particular if both X exponents are odd, a grouped center factor is impossible by observation 1.

### 5 left

Here r≡1 modulo 5, forcing \(4\mid v\), w even and η odd. Thus \(E\equiv2\bmod4\). No center prime can be 5 modulo 8 because its order would have a factor 4; the residue 7 of X+1 therefore requires a center prime 7 modulo 8, which belongs to \(Z-1\) by the odd-order rule. If 3 is left, \(Z\equiv1\bmod3\) (r≡1, w even) and Z−1 also contains 3, inconsistent with the grouped center. If 3 is center, \(Z\equiv-1\bmod3\) (r≡−1, η odd), putting 3 into \(Z+1\) and again contradicting grouping. This eliminates grouped pairs with 5 left.

### 5 center

Here \(r\equiv3\bmod5\); the two congruences at 5 give \(w-\eta\) even. Coprimality forces both w and η odd, and \(4\mid E\). The other center prime is 3 or 7 modulo 8 (needed to generate 7 with 5), and its order of 2 has 2-part respectively 2 or 1. Hence it always belongs to \(Z-1\).

If 3 is center, the two center exponents of X are odd and those of Y even, so grouping is impossible by observation 2. If 3 is left, r≡1 modulo 3 and w odd put 3 into \(Z+1\). Thus the grouped center factor would be \(Z-1\). If the other center prime t is 3 modulo 8 both X exponents are odd, again impossible. Otherwise t≡7 modulo 8; the X exponent at 5 is even and that at t is odd, while both Y exponents are even. By observation 1 the t exponent must grow (the only prime whose exponents could agree is 5). Hence its exponent in \(Z-1=5^\alpha t^\beta\) is its Y exponent, even. For w≥3 such a product cannot be 7 modulo 8; for w=1, its residue 1 modulo 8 forces \(\alpha\) even as well, so \(Z-1\) is square, already excluded.

**Thus all grouped 2+2 partitions are impossible.** The only possible partition is a left prime and a center prime in each of \(Z-1,Z+1\). Also w≠1: no left prime divides \(2r^\eta-1\equiv1\bmod p\) for \(p\mid r-1\).

## 3. Exclude both split patterns with 5 left

As before, w even, η odd, \(E\equiv2\bmod4\), no center residue 5 modulo 8. Write s for the center prime in \(Z-1\) and t for the one in \(Z+1\). The preceding order-sign argument forces \(s\equiv7\bmod8\) and \(t\equiv1\) or 3 modulo 8. Neither factor is square.

### 3.1. 3 center

Here t=3 (since \(Z\equiv-1\bmod3\)). Name C the other left prime besides 5. The X center exponent at s is odd and at 3 even, while both Y center exponents are even.

If \(w\equiv0\bmod4\), then 5 is in \(Z-1\):
\[
 Z-1=5^\alpha s^\beta,\quad Z+1=C^\gamma 3^\delta .
\]
Modulo 8 the first factor is 7, so \(\alpha\) is even and \(\beta\) odd. The gap exponent at s thus equals the odd X exponent, strictly less than the even Y exponent. The other center prime 3 must grow and \(\delta\) is its even Y exponent. Now \(Z+1\equiv1\bmod8\) forces \(C^\gamma\equiv1\bmod8\), and non-squareness forces \(\gamma\) odd. Thus \(C\equiv1\bmod8\). The left support 5,C cannot generate \(X/2\equiv7\bmod8\) (v≥8), contradiction.

If \(w\equiv2\bmod4\), then \(Z+1=5^\alpha3^\delta,\ Z-1=C^\gamma s^\beta\). For w≥6, residue 1 of Z+1 modulo 8 forces both exponents even, impossible. If w=2, C left divides Z−1, and \(r\equiv1\bmod C\) makes \(Z-1=4r^\eta-1\equiv3\bmod C\); C=3 contradicts 3 at the center.

Hence 3 cannot be center when 5 is left.

### 3.2. 3 left

Both left primes are 3,5. Since \(Z\equiv1\bmod3\), the split partition necessarily reads
\[
 Z-1=3^\gamma s^\beta,\quad Z+1=5^\alpha t^\delta,
\]
and \(w\equiv2\bmod4\). The center primes have the residues already identified.

If w≥6 then modulo 8, Z+1 is 1. If t≡3, this forces both exponents even, impossible; hence \(t\equiv1\), \(\alpha\) even, \(\delta\) odd (non-squareness). Modulo 8, Z−1 is 7, so \(\gamma\) even, \(\beta\) odd. The Y exponent at s is even, while the X exponent is odd. Its odd gap exponent therefore equals its X exponent, and s decreases. The other center prime t grows, so \(\delta\) equals its Y exponent. But \(Z+1\equiv2\bmod3\) gives \(t^\delta\equiv2\bmod3\) since \(\alpha\) is even. Therefore \(Y+1=s^{\text{even}}t^\delta\equiv2\bmod3\), contrary to r≡1 modulo 3. This leaves w=2.

### 3.3. w=2: exact Eisenstein-integer obstruction

Here v=4 and \(Z=4r^\eta\), \(\eta\) odd. From the same split factors modulo 8 (\(Z-1\equiv3,\ Z+1\equiv5\)) we obtain
\[
 \gamma\text{ odd},\quad\beta\text{ even},\quad\alpha\text{ odd}.
\]
Indeed \(s\equiv7\) and \(Z-1=3^\gamma s^\beta\), so 3 is attained only by odd \(\gamma\) and even \(\beta\). In \(5^\alpha t^\delta\), t is 1 or 3 modulo 8, so \(\alpha\) is odd. The Y exponent at s is even (t is 1 or 3), and its X exponent is odd. Thus s grows, its Y exponent is \(\beta\), and \(Y+1=s^\beta t^j\) for j≥1.
Since \(Z-1>Y+1\), \(3^\gamma>t^j>3\), so \(\gamma>1\).

Write \(X/2=3^c5^d,\ r-1=2^u3^e5^f\). If c≠e, PR 215 equation (2) forces the gap exponent at 3 to be \(1+\nu_3(v)=1\), contradicting \(\gamma>1\). Thus c=e. Reducing the left endpoint identity modulo \(3^c\) gives \(3^c\mid2^4-1=15\), so c=e=1. Since the X odd part exceeds the Y odd part, d>f. Equation (2) at 5 gives \(f=1+\nu_5(v)=1\), hence
\[
 r=15\cdot2^u+1,\qquad 16r^a-1=3\cdot5^d,\qquad d\text{ odd}.
\]
Modulo 9, \(r\equiv1+6\cdot2^u\) and the binomial theorem give
\[
 16r^a-1\equiv6+6a2^u\equiv6\bmod9
\]
(the last equality because d odd), forcing \(3\mid a\), hence \(\eta=(a-1)/2\equiv1\bmod3\). Also \(4r^\eta-1=Z-1=3^\gamma s^\beta\) is divisible by 9; modulo 9 this gives \(3+6\eta2^u\equiv0\), forcing u even. Since \(\gamma\) is odd and \(\beta\) even, \(Z-1=3z^2\) for the odd integer \(z=3^{(\gamma-1)/2}s^{\beta/2}\). Thus
\[
 1+3z^2=4r^\eta,\qquad \gcd(\eta,6)=1.
\]
In the ring of Eisenstein integers \(R=\mathbb Z[(-1+\sqrt{-3})/2]\), set \(A=(1+z\sqrt{-3})/2\). This ring is norm-Euclidean (round the two coefficients in the basis \(1,\omega\); remainder norm \(x^2-xy+y^2\le3/4\)), hence a UFD. \(A\bar A=r^\eta\) and \(A+\bar A=1\), so the conjugate factors are coprime. The rational prime r must split: if it were prime in R, it would divide one of A or \(\bar A\), and hence both by conjugation, contradicting their sum. Nontrivial irreducible factors of r have norms multiplying \(r^2\), so two conjugate factors of norm r, nonassociate by coprimality. Hence A is a unit times the \(\eta\)-th power of one of them. As the units have order dividing 6 and \(\gcd(\eta,6)=1\), absorb the unit and write \(A=\lambda^\eta\) with \(N(\lambda)=r\).
Since η is odd,
\[
 \lambda^\eta+\bar\lambda^\eta=1
\]
is divisible by \(\lambda+\bar\lambda\) with a symmetric algebraic-integer quotient (a rational integer). Thus the trace is ±1, and \(\lambda=(\pm1+B\sqrt{-3})/2\) for an odd integer B. Taking norms gives \(B^2=(4r-1)/3=20\cdot2^u+1\). In absolute value \(B>1\); the two positive even integers \(B-1,B+1\) (replace B by its absolute value) have gcd 2 and product \(5\cdot2^{u+2}\). The factor of 2-adic valuation one cannot equal 2 (then B=3), so it equals 10, and the other is \(2^{u+1}\). They differ by 2, whence \(2^{u+1}=8\) or 12, so u=2. This gives r=61 and \(Y+1=121\) with only one center prime, contradiction.

**Theorem 1: every no-external-prime b=1 survivor must have 5 at the center.**

## 4. Reduce 5 center to a unique growth and residue pattern

Recall w,η odd, \(4\mid E\), w≥3. The other center prime t is 3 or 7 modulo 8; its order divides E/2 so it lies in \(Z-1\). Since the factors are split, 5 lies in \(Z+1\), and \(w-\eta\equiv2\bmod4\).

If 3 is left, \(Z\equiv-1\bmod3\) places 3 in \(Z+1\) too, which would then be a product of pure powers of 3 and 5. As \(Z+1\equiv1\bmod8\) (w≥3), both exponents would be even, impossible. Hence **3 and 5 are both at the center**. Name the left primes P,Q by the assignments
\[
 Z-1=3^\beta P^\alpha,\qquad Z+1=5^\delta Q^\gamma.
\]
At either left prime r≡1, so \(2^w\equiv1\bmod P\) and \(2^w\equiv-1\bmod Q\). As w is odd, P has odd order for 2, hence \(P\equiv1\) or 7 modulo 8; Q has order with 2-part 2, hence \(Q\not\equiv5\bmod8\).

The two center exponents in X are odd, while both are even in Y. Thus they change strictly, and the gap exponent of each equals the lesser corresponding exponent.

* If the exponent at 3 decreases, \(\beta\) is odd. The residue \(Z-1\equiv7\bmod8\) forces \(P^\alpha\equiv5\bmod8\), impossible for P≡1 or7. Hence 3 grows, \(\beta\) is even, and \(P\equiv7\bmod8,\ \alpha\) odd.
* If the exponent at 5 decreases, \(\delta\) is odd. Now \(Z+1\equiv1\bmod8\) forces \(Q^\gamma\equiv5\bmod8\), hence \(Q\equiv5\bmod8\), impossible. So 5 also grows, \(\delta\) is even, and \(Q^\gamma\equiv1\bmod8\). Since \(Z+1\) is not square, \(\gamma\) is odd, thus \(Q\equiv1\bmod8\).

**Theorem 2: the no-external-prime right-singleton b=1 branch can survive only in this exact form**:
\[
 \boxed{
 Z-1=3^{2b_0}P^{\alpha},\quad Z+1=5^{2d_0}Q^\gamma,\quad
 2r-1=3^{2b_0}5^{2d_0},\quad
 \alpha,\gamma\ \mathrm{odd},\ P\equiv7,\ Q\equiv1\bmod8.
 }
\]
In particular \(m=15\) times an odd square, because \(m=(Z^2-1)/(15PQ)\), and \(w,\eta\) are odd ≥1, w≥3, \(w-\eta\equiv2\bmod4\).

Let \(W=3^{b_0}5^{d_0}\). Then \(r=(W^2+1)/2\) and
\[
 (W-1)(W+1)=2^{u+1}P^eQ^f,\quad e\text{ odd}.
\]
Neither factor W±1 is a pure power of 2: if so \(W=2^k+1\) would require both k odd modulo 3's order and k even modulo 5's order; \(W=2^k-1\) requires \(4\mid k\) and two supporting primes 3,5, so Bang–Zsigmondy forces k=4 (then r=113 and r−1=112 has only one odd prime). Thus both even factors have exactly one of P,Q among odd primes. Their 2-adic valuations are 1 and u. Modulo 16, if the valuation-one factor contains P, it equals \(2P^e\equiv14\), so it must be W−1 (the alternative W+1≡14 would force the Q factor W−1≡12, with v₂=2, impossible for \(4Q^f\equiv4\)). If the valuation-one factor contains Q, it equals \(2Q^f\equiv2\), so it must be W+1 (the alternative W−1≡2 would force W+1≡4, with v₂=2, impossible for \(4P^e\equiv12\)). In either orientation the higher valuation is at least 4. Consequently
\[
 \boxed{W-1=2^\lambda P^e,\quad W+1=2^\mu Q^f,\quad
 \{\lambda,\mu\}=\{1,u\},\quad u\ge4.}
\]

## 5. Final size/valuation contradiction (no bound)

Put \(A=3^{b_0}, B=5^{d_0}\), so \(W=AB\), \(r=(W^2+1)/2\). The exact structure just proved is
\[
 Z-1=A^2 P^\alpha,\qquad Z+1=B^2Q^\gamma,\qquad
 W-1=2^\lambda P^e,\quad W+1=2^\mu Q^f.
\]
We show \(\alpha>e,\gamma>f\). Since the gap is \(D=2r(Z^2-1)\) and r is coprime to \(P,Q\), its valuations at P and Q are respectively \(\alpha,\gamma\). If both are strictly larger than the corresponding valuations e,f of Y, then the valuations of X must equal e,f. This would give \(X/2=P^e Q^f=(r-1)/2^u\), impossible since \(X/2>r-1\). It therefore suffices to prove the strict inequalities.

### \(\eta\ge3\)

Here w≥3 and \(Z=2^w r^\eta\ge8r^3=(W^2+1)^3\). If \(\alpha\le e\), then
\[
 Z-1=A^2P^\alpha\le A^2(W-1)<W^3,
\]
contradiction. If \(\gamma\le f\), then
\[
 Z+1=B^2Q^\gamma\le B^2(W+1)\le W^2(W+1)< (W^2+1)^3,
\]
also contradiction. Thus both strict inequalities hold.

### \(\eta=1\)

This is the only other possibility since η is positive odd. Now \(Z=2^w r=K(W^2+1)\) with \(K=2^{w-1}\).
As \(A^2\mid Z-1\) and \(A^2\mid W^2\), we have \(A^2\mid K-1\), hence \(K\ge A^2+1\) since \(K>1\).
Similarly \(B^2\mid Z+1\) gives \(B^2\mid K+1\), hence \(K\ge B^2-1\).
These give
\[
 \begin{aligned}
 Z-1 &\ge (A^2+1)(W^2+1)-1>A^2(W-1),\\
 Z+1 &\ge (B^2-1)(W^2+1)+1>B^2(W+1).
 \end{aligned}
\]
For the last strict inequality the difference is
\(W((B^2-1)W-B^2)>0\) because \(B\ge5,\ W\ge15\).
Using \(P^e\le W-1\) and \(Q^f\le W+1\) again proves \(\alpha>e,\gamma>f\).

In both cases the valuation contradiction at the left endpoint completes the exclusion.

**Theorem 3: No odd-m, rank-six, right-singleton b=1 match can have its gap supported entirely on the common radical.** By the previous reductions (left singleton PR 207, right singleton b≠1 PR 209, b=1 with even a or a=1 PR 214/215, odd starts excluded by reciprocity), this closes **every rank-six odd-m configuration without external gap primes**, conditional on the preceding structural reduction to these patterns. It follows that any such rank-six odd-m match necessarily has at least one external prime divisor of its gap. The case with external primes, even m, and larger support are not excluded; this is not a solution of the full Erdős problem.

The identities of PR 215 also give \(\nu_3(E)=2b_0-1,\ \nu_5(E)=2d_0-1\), so \(15E\ge2r-1\). No claim of global solution, and no numerical upper bounds on a, v, r or m have been imposed. Selected exact algebraic and modular steps are checked in Lean; the full UFD and classical primitive-divisor inputs are written arguments.
