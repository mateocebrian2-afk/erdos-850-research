# Both mixed placements of 3 and 5 are impossible for arbitrary odd multipliers

Continuation of [PR 239](../right_single_both_center_global_closure/README.md) under the prior exact-six support, odd-m, right-singleton reduction b=1. The proof does not assume any number of external primes, g, or unchanged endpoint exponent. Retain \(r\equiv1\bmod4,\ r\ge61,\ a\) odd, v even, \(X/2=2^v r^a-1\), \(Y/2=r-1\). Both odd left parts are 3 modulo4, and \(v\ge4\) because the two odd left primes divide \(2^v-1\); hence \(X/2=7\bmod8\). The right halves r and \(2^vr^a\) differ by an even square multiplier, so the common-squareclass obstruction of PR 220 always applies.

## 1. 3 left and 5 center

Here \(X/2=3^c C^d,\ r-1=2^u3^e C^f,\ r=1\bmod3,\ r=3\bmod5\).
The center companion s to 5 must be 3 or 7 modulo8, so the two independent residues force \(Y+1=W^2\), \(W=5^H s^J\). Modulo5 both left halves are 2, a nonresidue.

The X residue 7 modulo8 forces C=5 or 7 modulo8:
* If C=5, then c,d odd, and the negative X character modulo5 makes C a residue modulo5. Y odd part 3 modulo4 requires e odd, so the negative Y character modulo5 forces u even. If f odd the two left halves have shared squareclass 3C, impossible by PR 220. Thus f even.
* If C=7, then c even,d odd, and the negative X character makes C a nonresidue modulo5. Since \(e+f\) odd (Y odd part 3 modulo4), the Y character forces u even. If f odd then e even and both halves have squareclass C, impossible. Thus f even and e odd.

In both cases \(r-1=3V^2\), and \(W^2=2r-1\) gives \(W^2-6V^2=1\). The positive Pell solutions have traces \(T_n\) of \((5+2\sqrt6)^n\); \(5\mid W\) requires n odd and gives W=5 modulo8 by the trace recurrence (PR 228). Since s=3 or7 modulo8 and \(W=5^H s^J\), H odd and J even. Thus \(W=5A^2\), whence \(25A^4-6V^2=1\). The [Bennett–Walsh uniqueness theorem, Theorem 1.2, *Proc. AMS* 127 (1999), 3481–3491](https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf#page=2) applies with squarefree 5 and 6. The explicit solution (A,V)=(1,2) is unique, so W=5,r=13: contradiction. This closes the whole mixed allocation, independently of external count.

## 2. 5 left and 3 center: reduce the Y center trace

Now
\[
 X/2=C^c5^d,\quad r-1=2^u C^e5^f,\quad X+1=3^i s^j,\quad
 Y+1=3^{2H}s^{2J}=W^2,
\]
with r=1 modulo5 and r=−1 modulo3. As before s=5 or7 modulo8 and Y center square. The X left residue forces C=3 or7 modulo8, c odd, d odd if C=3 and d even if C=7. Y odd part 3 modulo4 gives e odd. From the X left identity modulo3, \(C^c5^d=1\bmod3\), hence \(C=(-1)^d\bmod3\). The Y identity gives \(u+d+f\) even. If d,f had the same parity, u even and both left halves would have common squareclass (C or5C), impossible by PR 220. Thus u odd (≥3) and d,f opposite parity.

### 2.1. Split W−1 and W+1

Since \(W^2-1=2(r-1)=2^{u+1} C^e5^f\), neither neighbor is pure2:
* If W=2^k+1, 3|W requires k odd, k≥3 (W has two center primes); then r−1=\(2^k(2^{k-1}+1)\) has odd part 1 modulo4, impossible.
* If W=2^k−1, 3|W requires k even. The Bang–Zsigmondy count for odd support \(\{3,s\}\) gives \(\tau(k)-1-\mathbf1_{6\mid k}\le2\), so k=2,4,6. k=2 gives only one center prime, k=4 gives W=15 with 5 at center contrary to 5 left, and k=6 gives W=63,r=1985 composite.

Hence each neighbor contains exactly one odd prime, with valuations at 2 being 1,u (both odd). Modulo3:
* If C=3 modulo8, then d odd,f even, C=−1 modulo3, and \(W-1=2^\lambda5^f,\ W+1=2^\mu C^e\). If \(\lambda=1\), W−1=2 modulo16 and W+1=4 modulo16 forces u=2. If \(\mu=1\), W+1=6 modulo16 and W−1=4 modulo16 likewise forces u=2. Both contradict odd u.
* Thus C=7 modulo8, d even,f odd, C=1 modulo3, and \(W-1=2^\lambda C^e,\ W+1=2^\mu5^f\). If μ=1, W+1=10 modulo16, W−1=8 modulo16, so u=3 and W=1 modulo8. For s=5 or7 and W=3^H s^J this implies H,J even, W=A_0². Then \((A_0-1)(A_0+1)=8 C^e\), gcd2, with one pure2 factor; their valuations at 2 are 1,2, so the pure factor equals 2 or4, forcing \(A_0\le5\). But \(A_0\) is divisible by 3 and s, hence ≥21. Impossible.

Therefore
\[
 W-1=2 C^e,\qquad W+1=2^u 5^f,\qquad W\equiv7\bmod8,
\]
where C=7 modulo8,c,e odd,d even,f odd,u odd. If s=5 modulo8, W residue7 gives H,J odd and X center residue7 gives i,j odd. Hence \(W=M A^2,\ X+1=M S^2,\ M=3s\), with A,S supported only on3,s. If s=7 modulo8, W residue7 gives H even, J odd and X gives i even, j odd; thus \(W=M A^2,\ X+1=M S^2,\ M=s\), with A,S again supported on3,s and \(3\mid A\) (H positive even).

In either case W−1=2C^e and X/2=C^c5^d furnish two distinct positive solutions
\[
 M A^2-2C V^2=1,\quad M S^2-2C U^2=1,\qquad
 V=C^{(e-1)/2},\quad U=C^{(c-1)/2}5^{d/2}.
 \tag{L}
\]
They differ because \(X+1>Y+1=W^2>W\). We now exclude this situation by extending the PR 233 quotient lemma.

## 3. Smooth-coordinate uniqueness for (L)

Let s be an odd prime distinct from 3,5,C. In the case \(M=3s\) we have s=5 modulo8, and at least one of the proposed positive smooth-coordinate solutions has its y coordinate supported on C alone (V above). In the case \(M=s\), one of the proposed x coordinates is divisible by3. We prove that in either case two proposed solutions are impossible.

As M and 2C are coprime nonsquare squarefree integers, every positive solution of \(M x^2-2C y^2=1\) has
\[
 x\sqrt M+y\sqrt{2C}=\theta_0^N,\qquad N\text{ positive odd},
\]
where θ₀ is the least positive solution. The proof is exactly the elementary quotient-unit/minimality argument of PR 233: quotients are ordinary integral norm-one units in \(\mathbb Z[\sqrt{2MC}]\), θ₀² must equal the fundamental unit (otherwise division by it gives a smaller positive solution, or θ₀ itself would be an ordinary unit, contradicting its irrational trace). Write \(T=M x_0^2\), then the x-coordinate is \(x_N=x_0F_N(T)\) for
\[
 F_N(T)=\sum_{j=0}^{(N-1)/2}\binom N{2j}T^{(N-2j-1)/2}(T-1)^j .
\]
The y-coordinate is also divisible by \(y_0\), by the odd-power expansion of the difference of the two conjugate powers (the same binomial argument with odd terms). Hence existence of any smooth x implies \(x_0\) supported on3,s; existence of V supported on C gives \(y_0\) supported on C. For odd m|N, \(F_m(T)\mid F_N(T)\) by the composition identity of PR 233. For N>1 we have \(F_N(T)>N\) from its last term.

### 3.1. Show 3 divides T

If M=3s this is immediate. If M=s and \(3\nmid x_0\), then \(T=1\) or2 modulo3. The odd-index polynomial recurrence (write k=(N−1)/2)
\[
 R_0=1,\quad R_1=4T-3,\quad R_{k+2}=(4T-2) R_{k+1}-R_k
\]
gives no zero modulo3: for T=1 the sequence is constant 1, and for T=2 it repeats \(1,2,2,1\). Consequently no x_N could be divisible by3, contrary to the proposed A. Thus \(3\mid x_0\), so for M=s we have \(9\mid T\).

In both cases T is divisible by 3 and s.

### 3.2. The index cannot be divisible by s

By the binomial expression for the odd prime s≥7,
\[
 F_s(T)\equiv (-1)^{(s-1)/2}s\bmod{s^2}.
\]
Indeed the leading term \(T^{(s-1)/2}\) is divisible by \(s^2\); the intermediate coefficients are divisible by s and their terms contain T; the last term is \(s(T-1)^{(s-1)/2}\). Thus its s-valuation is exactly one. Also \(F_s(T)\equiv(-1)^{(s-1)/2}s\bmod3\ne0\) (its constant term) and \(F_s(T)>s\). Hence F_s has a prime outside3,s and cannot divide a smooth \(F_N(T)\).

### 3.3. The index cannot be divisible by 3

If M=s, then \(9\mid T\) and \(F_3(T)=4T-3\) has 3-valuation one, is coprime to s, and exceeds 3. Thus smoothness is impossible.
If M=3s, then \(F_3(T)=3(4s x_0^2-1)\) has factor in parentheses coprime to s and greater than one. If it is coprime to 3, again impossible. Otherwise, for it to be smooth it must equal \(3^h\), h>0. Necessarily \(3\nmid x_0\), and since x₀ is smooth we get \(x_0=s^b\). Thus
\[
 4s^{2b+1}-1=3^h.
\]
As s=5 modulo8, s=1 modulo4, so modulo16 gives \(h=1\bmod4\). But the least Pell solution satisfies \(3s^{2b+1}-1=2C y_0^2\), with \(y_0\) supported on C. Substitution gives
\[
 3^{h+1}-1=8C y_0^2.
\]
Write k=(h+1)/2 odd. If k>1, both \(3^k-1\) and \(3^k+1\) contain an odd prime (their usual odd geometric quotients >1), and their gcd2 makes these primes distinct, contradicting the single odd prime C on the right. If k=1 then h=1 and \(4s^{2b+1}=4\), impossible. Thus F3 cannot divide any smooth coordinate ratio.

### 3.4. Finish

An odd smooth index N must now be coprime to 3 and s. Because \(3s\mid T\), the constant-term formula \(F_N(T)\equiv(-1)^{(N-1)/2}N\bmod3,s\) makes the ratio coprime to both. The only smooth positive such ratio is one, impossible when N>1 by growth. Thus every proposed smooth coordinate is the least solution (N=1), contradicting the two distinct solutions of (L).

This completes the proof for **5 left and 3 center**.

## Conclusion

Combining both sections with [PR 239](../right_single_both_center_global_closure/README.md) and [PR 238](../left_single_fermat_center_closure/README.md):
* the entire left-singleton orientation with odd m is excluded;
* the right-singleton b=1 orientation cannot have both 3 and 5 at center, nor either mixed support allocation.

These results hold for arbitrary external prime counts and multiplicities, conditional on the prior rank-six support reduction. Thus the remaining odd-m rank-six patterns must be right singleton with **3 and 5 both left or 5 external**. This is not a solution of all #850. New smooth-coordinate arguments are written elementary proofs with the ordinary Pell-unit parametrization; selected transfer, polynomial congruences and parity steps are kernel-checked in Lean. Bennett–Walsh and the earlier structural proofs are explicit external or written inputs.
