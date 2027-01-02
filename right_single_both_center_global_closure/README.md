# Both 3 and 5 center impossible for every odd multiplier

Continue PRs [233](../right_single_one_external_center_closure/README.md), [237](../two_external_pell_orders/README.md), and [238](../left_single_fermat_center_closure/README.md) under the prior exact-six support and odd-m reduction. PR 238 excludes the entire left-singleton orientation. Here we close the right-singleton pattern with both 3 and 5 at the center, **without any condition on the number of external primes or on \(g=\gcd(v,a-1)\)**. This includes a=b=1.

Use the inherited notation
\[
 X/2=P^cQ^d=2^v r^a-1,\quad Y/2=r-1=2^uP^eQ^f,
 \quad X+1=3^i5^j,\quad Y+1=3^{2H}5^{2J}=W^2 .
\]
Here r prime, P,Q distinct odd supporting primes different from 3,5,r, \(r=1\bmod4,\ r=−1\bmod3,\ r=3\bmod5,\ a\) odd, v even, u≥2. The center X exponents i,j are odd and Y exponents even by their residues modulo8. Also \(P,Q\mid2^v-1\) (r=1 modulo both), so v=2 would force P=Q=3; hence v≥4, \(X/2\equiv7\bmod8\). Both odd left parts are 3 modulo4 by crossed reciprocity. Finally \(X/2=r-1\bmod3,5\), since the gap is divisible by 3 and 5. Thus the X left part has positive character modulo3 and negative character modulo5.

## 1. Split W−1 and W+1; general parity facts

From \((W-1)(W+1)=2(r-1)=2^{u+1}P^eQ^f\), the two even factors with gcd2 each contain one of the left odd primes. To see neither is pure2, if \(W=2^k+1\), 3|W forces k odd while 5|W forces k even. If \(W=2^k-1\), then k is divisible4, and k>4 gives a primitive divisor of order k distinct from 3,5 by Bang–Zsigmondy (base 2, order not six). Thus k=4 gives W=15,r=113, whose r−1=112 has only one odd prime. Both impossible.

Rename P,Q by the assignments:
\[
 W-1=2^\lambda P^e,\quad W+1=2^\mu Q^f,\quad \{\lambda,\mu\}=\{1,u\}.
\]
Because both 3 and 5 divide W, modulo3 and5 the minus neighbor is −1 and the plus neighbor is +1. If e even, the first identity modulo3 forces λ odd, while its quadratic character modulo5 forces λ even. Hence e odd, and the characters of P modulo3 and5 are respectively \((-1)^{\lambda+1}\) and \((-1)^\lambda\), opposite signs.

If f even, the plus identity forces μ even (character modulo5). If f odd, Q has the same character \((-1)^\mu\) modulo3 and5. **Whenever f odd, c is odd**: the X left part \(P^cQ^d\) has opposite characters modulo3 and5, and their product is therefore \((-1)^c=-1\).

## 2. W cannot be 1 modulo8

If W=1 modulo8, the independent residues of 3 and 5 imply H,J even, so \(W=A_0^2\) with \(A_0=3^{H/2}5^{J/2}\). Then \((A_0-1)(A_0+1)=2^\lambda P^e\). At least one of these two even factors of gcd2 is pure2. The argument of Section 1 applied to \(A_0\) rules out \(A_0-1\) pure2 and forces \(A_0=15\) if \(A_0+1\) is pure2. Thus W=225 and \(r=(225^2+1)/2=25313=17\cdot1489\) composite. Contradiction.

## 3. W cannot be 3 or 5 modulo8

### W=3 modulo8

Then λ=1, μ=u=2, with P=1 modulo4 (e odd), and the Y odd left part 3 modulo4 forces Q=3 modulo4, f odd. Hence c odd by Section 1.

If W=3 modulo16, then \(W-1=2\bmod16\) means P=1 modulo8, and \(W+1=4\bmod16\) makes \(Q^f=1\bmod4\), contradiction. Therefore W=11 modulo16, hence \(W-1=10\bmod16\) gives P=5 modulo8. The X residue \(P^cQ^d=7\bmod8\), c odd, Q=3 modulo4 now forces Q=3 modulo8 and d odd. Therefore c,e,d,f all odd and u even, so \(X/2,Y/2\) have a common squareclass PQ, while their right endpoint halves are r and \(r Z_0^2\) with \(Z_0=2^{v/2}r^{(a-1)/2}\) positive even. This is impossible by PR 220's minus-form Pell descent.

### W=5 modulo8

Then λ=u=2, μ=1. The plus relation forces f odd (μ odd), hence c odd. Characters of P and Q modulo3 both negative, since λ even and μ odd. The X left part has positive character modulo3, hence \(c+d\) even, so d odd. Again all four left exponents odd and u even imply the forbidden same-squareclass Pell configuration.

## 4. W=7 modulo8, then f odd and W=15A²

Now λ=1 and μ=u≥3. If W=7 modulo16, its minus neighbor says P=3 modulo8, and its plus neighbor forces u=3. Thus f odd, c odd. Modulo3 the P character is positive and Q character negative (u odd), so d even. Then \(P^cQ^d=3\bmod8\), contradicting X left residue 7.

It remains W=15 modulo16. Then \(P=7\bmod8,\ u\ge4,\lambda=1,\mu=u\). Also H,J odd since W=7 modulo8; write \(W=15A^2\) with A supported only on3,5.

If f even then μ=u even by the plus character, and \(W+1=B^2\) with \(B=2^{u/2}Q^{f/2}\) divisible4. The factors \(B-1,B+1\) of W are coprime odd integers, each a pure prime power of one of 3,5. If u≥6 then B=0 modulo8 and B−1=7 modulo8, impossible. If u=4 then \(B-1=3^H,\ B+1=5^J\). Their difference is 2 with both exponents odd. By the elementary PR 214 lemma, H=J=1: modulo7 odd-power residues force H,J=1 modulo6, and if H>1 the equation modulo9 would require J=5 modulo6. Hence B=4, whereas \(Q^{f/2}>1\). Contradiction. Thus **f odd**, and Section 1 gives c odd.

## 5. Contradiction using smooth Pell uniqueness

If d even, the two distinct centers W and X+1 now give two smooth solutions of the same generalized Pell equation. Since \(W=15 A^2\) and \(W-1=2P^e\) with e odd,
\[
 15A^2-2P V^2=1,\quad V=P^{(e-1)/2}.
\]
Since \(X+1=15S^2\) where \(S=3^{(i-1)/2}5^{(j-1)/2}\) and \(X/2=P^cQ^d\) with c odd,d even,
\[
 15S^2-2P U^2=1,\quad U=P^{(c-1)/2}Q^{d/2}.
\]
Both A and S use only primes3,5; they differ since \(X+1>Y+1=W^2>W\). The elementary smooth-coordinate uniqueness lemma proved in PR 233 (odd Pell-unit powers, ratio-polynomial obstruction) excludes this.

Thus d odd. Then c,e,d,f all odd. If u even, both left squareclasses PQ coincide and we again have the even-coordinate Pell contradiction. If u odd, the P character modulo3 is positive and the Q character negative, from the minus/plus neighbors. Since d odd, the X left part has negative character modulo3. But \(X/2\equiv r-1=1\bmod3\), a contradiction.

All possibilities have been excluded.

**Theorem.** Under the prior rank-six odd-m right-singleton reduction b=1, **both 3 and 5 at the center is impossible for arbitrary external prime content and arbitrary exponents**. This includes equal a=b=1; neither g nor the distribution of external primes was used.

Combined with PR 238, every remaining rank-six odd-m match is right-singleton with b=1, and its center cannot have prime support \(\{3,5\}\). For exactly two external primes, the previous right-center reduction in PR 237 is thus strengthened to full closure of that allocation; the configurations with one or both 3,5 on the left or 5 external still remain. Larger support and even m remain open. No unrestricted solution of #850 is claimed.

The proof uses the prior exact-six support reduction, the elementary difference-of-powers and smooth-coordinate uniqueness lemmas, and classical primitive divisors for a single factorization. New parity and squareclass transfer steps are separately checked in Lean.
