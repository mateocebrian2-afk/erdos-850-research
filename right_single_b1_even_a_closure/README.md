# Right singleton b=1: all even a excluded; unbounded exponent-order obstructions

Continuation of [PR 212](../right_single_b1_exponent_bounds/README.md). Retain exactly six support primes, odd multiplier m, b=1, and
\[
 X/2=2^v r^a-1=P^cQ^d,\quad r-1=2^uP^eQ^f,\quad
 X+1=2^{v+1}r^a-1=s^i t^j,\quad Y+1=2r-1=s^k t^h,
\]
with \(u,v\ge2,\ r=1\bmod4,\ r\ge61\), \(P,Q,r,s,t\) distinct odd primes. The center residues are 7 and 1 modulo 8, respectively. As before \(mPQst=2^v r^{a-1}-1\), and 3 cannot be r. No upper bound on m is used below.

## 1. Two elementary power facts

**Lemma A.** For odd positive c,d, \(5^d-3^c=2\) implies \(c=d=1\). Modulo 7, the odd exponent residues of 3 are \(3,6,5\) and of 5 are \(5,6,3\) (exponents 1,3,5 modulo 6). Difference 2 forces **both exponents 1 modulo 6**. If c≥3, then modulo 9 the right expression \(3^c+2\) is 2 but \(5^d\) is 5, contradiction. Thus c=1 and d=1.

**Lemma B.** If \(A=2^w r^n\), \(w\ge3,\ n\ge1,\ r\) prime \(r\equiv1\bmod4,\ r\ge61\), then \(A+1\) is not an even power of 3. Indeed if \(A+1=3^{2k}\), set \(z=3^k>1\).
\[
 (z-1)(z+1)=2^w r^n,\qquad \gcd(z-1,z+1)=2.
\]
Exactly one factor has 2-adic valuation one; the odd prime r can occur in only one factor. If the valuation-one factor contains no r, it equals 2, forcing z=3 and A=8, impossible. Otherwise the two factors, in some order, are \(2r^n,2^{w-1}\), so \(r^n=2^{w-2}\pm1\). If w=3 these possibilities are 1 and 3, impossible. For w≥4, \(r^n\equiv1\bmod4\) forces the plus sign: \(z-1=2^{w-1}, z+1=2r^n\). Hence \(3^k-1=2^{w-1}\). If k>1 odd, \((3^k-1)/2\) is odd greater than one; if k is even the two factors \(3^{k/2}\pm1\) must be powers of 2 differing by 2, necessarily 2 and 4. Thus k=1 or 2 and \(r^n\le5\), contradiction.

## 2. All even a are impossible, regardless of m

Write \(a=2n,\ n\ge1\). Since 3 belongs to one of the positions, there are exactly two cases.

### 2.1. r≡1 (mod 3): 3 on the left

Here P=3 (rename the two left primes) and \(3\mid X/2\) makes v even. Put \(w=v/2\ge1,\ A=2^w r^n\). Then
\[
 (A-1)(A+1)=3^c Q^d.
\]
The two odd factors are coprime and both exceed one; each is a pure power of one of the two left primes. Moreover \(r\equiv1\bmod Q\).

* For w odd, \(A\equiv-1\bmod3\), so \(A+1=3^c,\ A-1=Q^d\). If w=1, \(A-1\equiv1\bmod Q\), contradiction. If w≥3, \(A+1\equiv1\bmod8\) makes c even, forbidden by Lemma B.
* For w even, \(A\equiv1\bmod3\), so \(A-1=3^c,\ A+1=Q^d\). If w≥4, \(A-1\equiv7\bmod8\), impossible for a power of 3. Thus w=2, and \(A+1\equiv5\bmod Q\) forces Q=5. Now \(A=4r^n\equiv4\bmod8\), so \(c,d\) are odd and \(5^d-3^c=2\). Lemma A forces A=4, impossible.

### 2.2. r≡−1 (mod 3): 3 at the center

Here 3 divides \(Y+1=2r-1\), hence \(X+1=2^{v+1}r^{2n}-1\), so v is odd. Put \(w=(v+1)/2\ge2,\ A=2^w r^n\). The coprime factors \(A-1,A+1\) of \(X+1=A^2-1\) are pure powers of the two center primes, one of which is 3.

If w≥3, \(A-1\equiv7\bmod8\) cannot be a power of 3; hence \(A+1\) is a power of 3 and its exponent is even by \(A+1\equiv1\bmod8\). Lemma B excludes this. Therefore w=2, v=3, and \(A\equiv4\bmod8\). Now \(A-1\equiv3,\ A+1\equiv5\bmod8\), whence
\[
 A-1=3^c,\quad A+1=C^d,\quad c,d\text{ odd}.
\]
Modulo 3, \(4r^n\equiv1\) forces n even. As \(r\ne5\), \(r^{2n}\equiv1\bmod5\) (2n is a multiple of 4), and \(X+1=16r^{2n}-1\equiv0\bmod5\). Thus the second center prime C must equal 5. But Lemma A again forces A=4, impossible.

**Theorem 1: a is odd in every b=1 right-singleton configuration.** In particular the entire even-a branch is removed for arbitrary m, superseding the bounded search for even exponents in PR 212.

## 3. Use the center resultant locally, not merely as a size bound

For odd a, the exact gap \(mPQst=2^v r^{a-1}-1\) is divisible by 3 (3 in the common support, distinct from r); hence v is even. By PR 212 the resonance \(a=v+1\) is impossible. Put
\[
 E=|v+1-a|>0,\qquad S=st,\qquad L=2^E-1.
\]
Thus E is positive even and \(S\mid L\). The proof of the resultant also gives **for every center prime \(q\) and positive integer h**:
\[
 q^h\mid X+1,\quad q^h\mid Y+1
 \ \Longrightarrow\ q^h\mid L. \tag{1}
\]
Indeed \(2r\equiv1\bmod q^h\) and \(2^{v+1}r^a\equiv1\bmod q^h\). If \(v+1>a\), write \(X+1=2^E(2r)^a-1\); if \(a>v+1\), write \(2^E(X+1)=(2r)^a-2^E\).
In particular if \(q^2\mid Y+1\) but \(\nu_q(L)=1\), then \(q\) divides \(X+1\) **exactly once**, by reducing the same relations modulo \(q^2\). Also
\[
 X+1>L \tag{2}
\]
because \(2^{v+1}r^a>2^{|v+1-a|}\) (for a≥v+2, use r>2; otherwise immediate).

When E is a power of 2 all odd primes dividing L have order for 2 a power of 2. These primes are 3,5, or 1 modulo 8. Therefore \(X+1\equiv7\bmod8\) forces center primes 3 and 5, both its exponents odd and both Y+1 exponents even. The valuations of 3 and 5 in L are one (Fermat factorization of \(2^E-1\); both must occur). By (1) and the modulo-square observation above, both exponents of X+1 are one. Thus \(X+1=15\), impossible.

**Theorem 2: E cannot be a power of 2, for any m.**

## 4. Two unbounded families for the resultant's odd part

Use that if 5 is not external, then 5 is a support prime: with a odd and v even, the ratio of the right endpoints \(2^v r^{a-1}\) is a square modulo 5 if 5 is absent from the support. Both endpoints then lie in residues 3 or 4, and same quadratic character forces equality of residues; 5 would be external. Also 5 cannot be r.

### E=2ℓ^j, ℓ>5 prime, j≥1

Here 5 cannot be a center prime because its order 4 does not divide E. Every prime of L except 3 is 1 modulo \(\ell\). If 3 is a center prime, its companion t must be 5 or 7 modulo 8 to generate 7. A residue-5 prime has 2-order divisible by 4, by the supplementary quadratic law for 2 and Euler's criterion; this is impossible because \(4\nmid E\). A residue-7 companion forces the exponent at 3 even in both centers, contradicting (1) and \(\nu_3(L)=1\) (LTE as \(3\nmid E\)). Hence 3 is left.

If 5 were not external, it too would be left, so \(r-1=2^u3^e5^f\). Both center primes are 1 modulo \(\ell\); from \(2r-1=Y+1\equiv1\bmod\ell\) obtain \(\ell\mid r-1\), contradiction. We have proved:

**Theorem 3: E=2ℓ^j with \(\ell>5\) cannot occur without external 5.**

### E=4ℓ^j, ℓ>5 prime, j≥1

Suppose 5 is not external. By order divisibility, every prime of L other than 3,5 is 1 modulo \(\ell\), and the valuations of 3 and 5 in L are one by LTE. If neither 3 nor 5 is a center prime then both are left, and the same argument with \(r-1=2^u3^e5^f\) is impossible.

If both are center primes, Y+1 is a square and the modulo-square observation in section 3 makes \(X+1=15\), also impossible. Thus exactly one center prime is \(q=3\) or 5. Call its companion t. As \(X+1\equiv7\bmod8\), the companion must have residue 5 or 7 (if q=3), or 3 or 7 (if q=5). Residue 7 forces the exponent of q even in both centers, inconsistent with (1). In the remaining pair, residues 3 and 5 are independent, whence Y+1 is square and X+1 has both exponents odd. Its exponent at q is one by the modulo-square observation, and its exponent x at t is at least three, since \(X+1=qt=S\mid L\) would contradict (2). In fact \(x>\nu_t(L)\) by (2). The Y+1 exponent y at t is even positive. Thus \(t^2\) divides both centers, so by (1), \(t^2\mid L\). Since \(t\equiv1\bmod\ell\), t is distinct from \(\ell\) and coprime to E. The order modulo \(t^2\) divides both E and \(t(t-1)\) (Euler's theorem), hence divides \(t-1\). We have
\[
 t^2\mid2^{t-1}-1,\qquad t\mid m.
\]
The second statement follows since \(t^2\mid D\) whereas the common radical contains t only once.

As in PR 212, t cannot be the classical Wieferich primes 3511 (7 modulo 8) or 1093 (2-order \(364=4\cdot7\cdot13\), impossible for E). Therefore **Theorem 4: a new Wieferich prime in the center that divides m is forced throughout E=4ℓ^j with \(\ell>5\), if external 5 is absent**, not just when a=1. The published Dorais–Klyve 2011 [search](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html) would imply \(m\ge6.7\cdot10^{15}\); the [PrimeGrid report](https://www.primegrid.com/forum_thread.php?id=10037&menu=left) extends that external bound to \(2^{64}\). Neither computation is reproduced here.

There is an exact refinement. Because \(x>\nu_t(L)\), the two summands in either relation of section 3 must have equal t-valuation (else the smaller would be the valuation of X+1). The LTE formula gives
\[
 \boxed{\nu_t(L)=\nu_t((2r)^a-1)=y+\nu_t(a).} \tag{3}
\]
In particular x>y and consequently \(\nu_t(m)=y-1\) is **odd**. If \(t\nmid a\), the valuation of t in L is even.

## 5. Equal exponents a=b=1 force at least two external primes, without a bound

For a=1, E=v. Let z denote the number of distinct primes dividing m but outside the six-prime common radical. Assume \(z\le1\). Every odd prime of \(L=2^v-1=mPQst\) lies among P,Q,s,t, possibly r, and at most one external prime. Hence \(\omega(L)\le6\), and Bang–Zsigmondy implies \(\tau(v)\le8\). Since \(4\mid v\), v is a power of 2 or \(v=4\ell\) or \(8\ell\), for an odd prime \(\ell\). Powers of 2 are excluded by Theorem 2. For \(8\ell\), \(\ell\ne3\), all seven nontrivial divisors supply primitive primes, impossible. If \(v=24\), \(L=3^2\cdot5\cdot7\cdot13\cdot17\cdot241\) has six distinct primes; since z≤1, r must divide L. The only r≥61 with \(r\equiv1\bmod4\) in the list is 241, but \(2r-1=481=13\cdot37\) has prime 37 not dividing L, impossible. Values v=12,20 are excluded unconditionally by PR 211 section 2.3 and PR 212 section 6.

Now v=4ℓ with \(\ell>5\). Every prime divisor other than 3 and 5 is 1 modulo \(\ell\). In fact r cannot divide L: if it did, then \(r\equiv1\bmod\ell\) (r≠3,5) and \(\ell\mid r-1=2^uP^eQ^f\), but neither P nor Q can equal \(\ell>5\). Hence L has at most five distinct primes. Primitive orders \(2,4,\ell,2\ell,4\ell\) supply exactly five, so necessarily
\[
 2^\ell-1=A^\alpha,\qquad
 2^\ell+1=3B^\beta,\qquad
 2^{2\ell}+1=5C^\gamma,
\]
where A,B,C are distinct primes different from 3,5. (The odd factors \(2^\ell-1,2^\ell+1,2^{2\ell}+1\) are pairwise coprime; their valuations at 3 and 5 in L are one.) Modulo 8 the pure residual powers are respectively 7,3,5, forcing \(\alpha,\beta,\gamma\) **odd**. Therefore every prime valuation in L is odd.

By PR 212 section 5, external 5 cannot occur for a=b=1 and v=4ℓ. Theorem 4 and (3), with a=1, then force a center prime of even positive valuation in L. Contradiction.

**Theorem 5: a=b=1 forces at least two distinct external primes in m.** This is unconditional (no Wieferich search input needed).

### Further quantitative refinement for a=b=1, v=4ℓ^j with ℓ>5

As just shown r cannot divide L for this v either, and PR 212 excludes external 5. Theorem 4 forces t, and (3) shows \(\nu_t(L)\) even. The 2-order of t is either \(2\ell^h\) or \(4\ell^h\) for \(1\le h\le j\), according to residue 3 or 5 modulo 8. By LTE as \(t\nmid v\), its exact valuation in L occurs in a single cyclotomic factor
\[
 \frac{2^{c\ell^h}+1}{2^{c\ell^{h-1}}+1},\qquad c=1\text{ or }2.
\]
If that factor were supported only on t, it would be a perfect square, contradicting the signed Ljunggren theorem for the base \(-2^{c\ell^{h-1}}\) and length \(\ell>5\) ([Ljunggren 1943, Sats 1, pp.17–18](https://msleziak.com/temp/Ljunggren.pdf#page=1), which explicitly permits negative bases). Thus that factor has at least one additional distinct prime. To count it without double-counting, note every prime in that factor has order \(2c\ell^h\), except possibly \(\ell\) itself by LTE in the geometric quotient. But \(\ell\nmid L\): the order of 2 modulo \(\ell\) divides both \(\ell-1\) and \(4\ell^j\), hence divides 4, which would give \(\ell\mid15\), false. Therefore the additional prime is distinct from primitive primes of every other order. Primitive orders already supply \(3j+2\) distinct primes; we obtain at least \(3j+3\). Only four are supporting (r absent from L). Consequently
\[
 \boxed{z\ge3j-1.}
\]
In particular the count of distinct external primes grows linearly with the exponent j in this family.

## Scope

All these results apply to the six-support right-singleton b=1 odd-m setup, not the unrestricted problem. The full b=1 branch can now be restricted to odd a, a nonzero even resultant exponent with a nontrivial odd part, and the external/Wief­erich constraints above. General odd a, arbitrary E and sufficiently many external primes remain open. The algebra and modular tables below are isolated Lean checks, not a fully kernel-formalized structural proof; cited classical theorems are external inputs.
