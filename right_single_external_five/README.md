# Right-single endpoint with arbitrary odd multiplier: external 5 obstruction

Complementary continuation of PR 207. Work in the exact six-prime support pattern with one odd prime r at the **right** endpoint and an odd multiplier \(m=D/R_0\). By crossed reciprocity, name the starts \(X\equiv6,Y\equiv0\bmod8\), without assuming their size order. Write
\[
 X+2=2^{v+1}r^a,\quad Y+2=2r^b,\qquad
 X/2=2^v r^a-1=P^cQ^d,\qquad
 Y/2= r^b-1=2^uP^eQ^f.
\]
Here \(u,v\ge2\), all exponents are positive, \(r^a,r^b\equiv1\bmod4\), and the center primes s,t and r,P,Q are five distinct odd primes. We use the rank-six support pattern and the prime-power exclusion as before.

**Results, all without a bound on m:**

1. \(r=3\) is impossible for every odd m.
2. If \(r\equiv3\bmod4,\ r\ne3\), then **5 necessarily divides m and does not divide \(R_0\)**.
3. For \(r\equiv1\bmod4\), even \(b\ge4\) is impossible. Every odd \(b\ge3\) also forces **5 external**.
4. For \(b=2,\ r\equiv1\bmod4\), 5 also necessarily lies outside the support and divides m.

Thus a no-external-prime match in the entire right-single pattern must have \(r\equiv1\bmod4,\ b=1\). This last case and even m remain open, not claimed excluded.

## 1. The base 3

If \(r=3\), a,b are even. The odd part of \(3^b-1\) has exactly two distinct primes. By Bang–Zsigmondy (Zsigmondy 1892, [original scan](https://zenodo.org/records/2131326), [precise modern Lemma 1.2](https://www.sciencedirect.com/science/article/pii/S0097316507000945)), every divisor of b greater than two has a different primitive prime of the corresponding order. Hence \(\tau(b)-2\le2\). The possibilities are \(b=2,4,8\) or \(b=2\ell\) for an odd prime \(\ell\). The first two give \(3^2-1=8,\ 3^4-1=80\), with fewer than two odd primes. For b=8 the center is \(2\cdot3^8-1=13121\), a prime, contrary to its two-prime support.

For \(b=2\ell\), the two odd factors
\[
 (3^\ell-1)/2=P^e,\qquad (3^\ell+1)/4=Q^f
\]
are coprime and both exceed one. Ljunggren's [1943 square theorem, Sats 1, p.17 and signed-base argument p.18](https://msleziak.com/temp/Ljunggren.pdf) states that \((z^n-1)/(z-1)\) with integral \(|z|>1,n>2\) is not a square except \((z,n)=(3,5),(7,4)\). Applying it to \(z=-3\) shows f odd, hence \(Q\equiv1\bmod3\). But \(P^cQ^d=2^v3^a-1\equiv-1\bmod3\), so \(P\equiv-1\bmod3\). Since \(P^e\equiv1\bmod3\), e is even. Applying the same theorem with \(z=3\) gives \(\ell=5\), \(P=11,Q=61\). Reduction of \(2^v3^a-1=11^c61^d\) modulo 5 now forces v odd (a is even); reduction modulo 11 forces v even, because 2 is a nonresidue and \(3^a\) is a square. Contradiction.

## 2. A quadratic character obstruction at 5

The proof of PR 207 for the left endpoint has the following right-end counterpart. If 5 is not a support prime, each triple avoids zero modulo 5. Their right endpoints must lie in \(\{3,4\}\) modulo 5. These residues have opposite quadratic characters. If the two right endpoints have the same character, they are equal modulo 5 and 5 is an external gap prime. In particular this occurs whenever \(v\) and \(a-b\) are even (r is not 5 in that application).

If the residue-0 center \(Y+1\) is not a square, its two supporting primes have residues \(\{1,7\}\) or \(\{7,7\}\) modulo 8, exactly as in Section 2 of PR 206: any distinct nonidentity residues would force both exponents even at the residue-1 center. In particular neither 3 nor 5 can occur at the center in that case.

## 3. Right singleton prime 3 modulo 4

Suppose \(r\equiv3\bmod4,\ r\ne3\). Then a,b are even. Comparing right endpoints modulo 3 forces v even. The Y center \(2r^b-1\) is not a square because a square would yield \(-1\) as a square modulo r. Thus its support primes have residues as in Section 2, and 3 belongs to the left endpoint, say \(P=3,Q=C\).

If 5 were a support prime, it would therefore equal C. Put \(A=2^{v/2}r^{a/2}\). Then \(A\) is even and greater than 2. The coprime factors of
\[
 (A-1)(A+1)=3^c5^d
\]
are the positive pure powers \(3^c,5^d\), differing by 2. Also \(c\) is odd from \(X/2\equiv3\bmod4\).

For d odd, reduction modulo 8 forces \(5^d=3^c+2\). Modulo 7 the odd powers of 3 and 5 have residues 3,5,6; the only pair differing by +2 has \(3^c\equiv3,\ 5^d\equiv5\). Hence \(d\equiv1\bmod6\). If c exceeds one, reduction modulo 9 would instead require \(5^d\equiv2\), i.e. \(d\equiv5\bmod6\), contradiction. Thus \(c=d=1,A=4\), impossible because r is odd.

For d even, modulo 8 forces \(3^c=5^d+2\). The classical Nagell equation \(W^2+2=3^c\) with \(W=5^{d/2}\) has only \((W,c)=(1,1),(5,3)\) (see [Zhu–Le–Togbé, Lemma 2.11](https://files01.core.ac.uk/download/pdf/209215363.pdf#page=6)). Alternatively, a short argument for this subcase suffices: modulo 9 and 7 give \(d\equiv2\bmod6,c\equiv3\bmod6\), so \(W^2+2=Z^3\). The ring \(\mathbb Z[\sqrt{-2}]\) is norm-Euclidean by rounding the two coefficients (remainder norm at most \(3/4\)); the factors \(W\pm\sqrt{-2}\) are coprime because their common divisor has norm dividing 8 and \(Z^3\) odd. Unique factorization makes \(W+\sqrt{-2}=(A_0+B_0\sqrt{-2})^3\) after absorbing the unit. Its imaginary coefficient gives \(B_0(3A_0^2-2B_0^2)=1\), hence \(B_0=1,A_0^2=1\), and \(Z=3,W=5\). Thus \(c=3,d=2,A=26=2\cdot13\), forcing \(r=13\), contradiction.

So 5 is not a support prime. Since v,a,b are even, Section 2 forces **5 external**. This argument also establishes the small fact for later use: whenever \(A^2-1=3^c5^d\) with even \(A>2\) and odd c, one has \(A=4\) or 26.

## 4. Right singleton prime 1 modulo 4: b cannot be even and at least four

For \(r\equiv1\bmod4\), \(r+1\equiv2\bmod4\) and exceeds two, so the primitive-divisor theorem has no exception at order two. Every divisor \(d>1\) of b supplies a distinct odd prime of \(r^b-1\), disjoint from the odd primes of \(r-1\). Thus
\[
 \tau(b)-1+\omega_{\rm odd}(r-1)\le2.
\]
If b is even and at least four, necessarily \(b=4\) and \(r-1=2^w\). Since 3 divides \(r^4-1\) and cannot divide \(r-1\) or \(r^2+1\), the two odd prime supports force \(r+1=2\cdot3^h\). Then \(3^h-1=2^{w-1}\). If h odd and greater than one the odd geometric quotient prevents a power of two; if h even, the two even factors \(3^{h/2}\pm1\) are powers of two differing by 2, hence 2 and 4. Thus \(r=5,17\) only. For r=5, \(Y+1=1249\) is prime; for r=17, \((r^2+1)/2=145=5\cdot29\) would give at least three odd primes in \(r^4-1\). Both impossible, independent of all other multiplicities.

## 5. Odd b at least three: force 5 external

The theorem on \(z^2+1=2r^n\) (Størmer for odd n; see [Cohn, *Perfect Pell Powers*, 1996](https://doi.org/10.1017/S0017089500031207) or [Zhu–Le–Togbé, Lemma 2.6](https://files01.core.ac.uk/download/pdf/209215363.pdf#page=5)) excludes a square Y center when b is odd and exceeds one. Thus 3 and 5 are not center primes. Since r is not 3, 3 belongs to the left, \(P=3,Q=C\), and \(r\equiv1\bmod3\), so \(r\equiv1\bmod12\) and v is even. In particular r is at least 13, not 5.

The same primitive-order budget as Section 4, with 3 already dividing \(r-1\), gives b an odd prime, \(r-1\) supported on 2 and 3, and C of exact order b for r. Consequently \(C\ne5\) (as b does not divide 4). So 5 cannot be a support prime. Assume toward contradiction that 5 is not external either. The right endpoints, of distinct residues 3,4 modulo 5, must have opposite characters. Since v is even and b odd, this implies **a even and r a nonresidue modulo 5**. The right residue of Y must be 4 because \(2r^b\) is a residue. Hence \(r^b\equiv2\bmod5\), \(X+2\equiv3\bmod5\), and \(X/2\equiv3\bmod5\). Put \(A=2^{v/2}r^{a/2}\). The left factors \(A-1,A+1\) are coprime and must be pure powers \(3^c,C^d\).

### b greater than three

In this case \(C^f=(r^b-1)/(r-1)\), and f is odd by Ljunggren's square theorem above (r is at least 13). Modulo r, \(C^f\equiv1\). Hence \(C^d\) cannot be \(-1\bmod r\): otherwise raising to the odd exponent f would give \(1=-1\). Thus \(C^d=A+1,\ 3^c=A-1\).

* If \(r\equiv2\bmod5\), the quotient gives \(C^f\equiv1\bmod5\), hence \(C\equiv1\bmod5\) since f is odd. Then \(3^c C^d\equiv3\bmod5\) gives \(3^c\equiv3\), and the difference \(3^c-C^d\equiv2\bmod5\) forces \(3^c=C^d+2\), contradicting the preceding assignment.
* If \(r\equiv3\bmod5\), the condition \(r^b\equiv2\bmod5\) gives \(b\equiv3\bmod4\). Since \(r\equiv1\bmod4\), the cyclotomic quotient is b modulo 4. Thus \(C^f\equiv3\bmod4\), and f odd gives \(C\equiv3\bmod4\). The left product \(3^c C^d\equiv3\bmod4\) gives \(c+d\) odd. The relation \(C^d=3^c+2\equiv2\bmod3\) implies d odd; thus c even. Now \(3^c C^d\equiv1\cdot3=3\bmod8\) by that same relation, forcing \(v=2\). But \(A-1=2r^{a/2}-1\equiv1\bmod3\), contrary to \(3^c\).

Both residues fail.

### b equal to three: the remaining Pell obstruction

Now \(r-1=2^u3^{e-1}\) and \(3C^f=r^2+r+1\). The relation \(r^3\equiv2\bmod5\) forces \(r\equiv3\bmod5\), and therefore \(C^f\equiv1\bmod5\). Modulo r, \(3C^f\equiv1\).

If \(C^d=A+1,\ 3^c=A-1\), then modulo r we have \(C^d=1,3^c=-1\), and raising \(3C^f=1\) to d gives \(3^d=1\). But \(C^d=3^c+2\equiv2\bmod3\) makes d odd. Raising \(3^c=-1\) to d contradicts \(3^d=1\).

Thus \(C^d=A-1,\ 3^c=A+1\). Modulo r we have \(C^d=-1,3^c=1,3^d=(-1)^f\). If c is odd, raising the last congruence to c shows f even. If c is even, \(3^c\) is a square modulo 5 but \(3^c C^d\equiv3\bmod5\) is a nonresidue, so C is a nonresidue. Since \(C^f\equiv1\bmod5\), again f is even.

Set \(z=C^{f/2}\). Then \(r^2+r+1=3z^2\). Put \(t=(2r+1)/3\) (integral since \(r\equiv1\bmod3\)); the equation gives
\[
 (2z)^2-3t^2=1 .
\]
Write \(T_n+U_n\sqrt3=(2+\sqrt3)^n\), the fundamental positive Pell unit. Since \(T_n=2z\) is even, n is odd, \(n=2k+1\), \(k\ge1\) since r>1. The exact trace identity
\[
 U_{2k+1}-1=2 U_k T_{k+1}
\]
follows by expanding \((2+\sqrt3)(T_k+U_k\sqrt3)^2\) and using \(T_k^2-3U_k^2=1\). Consequently
\[
 r-1=3(T_{k+1}U_k).
\]
Since \(r-1\) is supported on 2 and 3, so is \(T_{k+1}\). But \(T_n\equiv2^n\bmod3\) and \(T_{n+2}\equiv-T_n\bmod4\), with \(T_0=1,T_1=2\); hence neither 3 nor 4 divides any \(T_n\). For \(n\ge2\), \(T_n\ge7\), impossible for a number supported on 2 and 3 divisible by neither 3 nor 4.

This eliminates b=3 in the same no-5-external assumption. Together, all odd b at least three force 5 external.

## 6. Further reduction at b=2

Assume \(r\equiv1\bmod4,b=2\). Since \(r=5\) gives \(r^2-1=24\) with only one odd prime, r is not 5. Nor can 5 be at the center: \(2r^2-1\equiv0\bmod5\) would require \(r^2\equiv3\bmod5\). The prime 3 belongs to the left endpoint, and the only possible placement of 5 is the other left prime C.

Suppose \(C=5\). Then \(r\equiv\pm1\bmod5\), and both right endpoints are 2 modulo 5, which forces v even. If a is even, Section 3's consecutive 3/5-power fact applies again: \(A=4\) or 26, with the latter forcing \(r=13\not\equiv\pm1\bmod5\). Impossible.

If a is odd, v even forces \(r\equiv1\bmod3\) since the right endpoints coincide modulo 3. Thus \(r+1=2\cdot5^f\), \(r-1=2^{u-1}3^e\): the odd parts of r−1 and r+1 are disjoint, 3 is in r−1 and r+1 has at least one odd prime. Reduction modulo 3 gives f even, say \(f=2h\). Then \(5^{2h}-1=2^{u-2}3^e\). The factors \(5^h\pm1\) share only a factor 2, so one is a power of 2. The plus factor is 2 modulo 4 and exceeds two, so \(5^h-1\) is a power of 2. If h odd and greater than one its odd geometric quotient is nontrivial; if h even, \(5^{h/2}\pm1\) would be powers of 2 differing by 2, forcing \(5^{h/2}=3\). Thus \(h=1,r=49\), not prime. Contradiction. This proves 5 cannot be supporting for b=2.

If 5 is not external, the right residues must be distinct, \(Y+2\equiv3,X+2\equiv4\bmod5\) because \(2r^2\) has nonresidue character. Thus \(r^2\equiv4\bmod5\) and \(r\equiv2,3\bmod5\). The residue of \(2^{v+1}r^a\) is a square, so \(v+a\) is odd. If \(r\equiv-1\bmod3\), the equality of the right endpoints modulo 3 instead gives \(v+a\) even. Therefore \(r\equiv1\bmod3\), v is even and a odd, as stated.

## 7. Finish b=2: 5 is mandatory externally

Still under the supposition that 5 is not external, Section 6 gives \(a\) odd, v even, \(r\equiv1\bmod12,\ r\equiv2,3\bmod5\), and \(C\ne5\). The disjoint odd supports of \(r-1,r+1\) force
\[
 r-1=2^{u-1}3^e,\qquad r+1=2C^f.
\]
At C we have \(r=-1\) and \(2^v r^a=1\), hence \(2^v=-1\bmod C\). Because v is even, \(C\equiv1\bmod4\). The odd parts of both left endpoints are 3 modulo 4 by crossed reciprocity, so c,e are odd.

Subtracting the two displayed equations gives
\[
 C^f-1=2^{u-2}3^e.
\]
If f is even, let \(Z=C^{f/2}\equiv1\bmod4\). The two factors \(Z-1,Z+1\) have gcd 2, and the plus factor has 2-adic valuation one and exceeds two. It must contain 3, hence \(Z+1=2\cdot3^e\). The minus factor is pure 2, so \(3^e-1=(Z-1)/2\) is a power of 2. Since e odd, this implies \(e=1\) by the odd geometric quotient. Then \(Z=5,r=49\), contrary to primality. Thus f odd. Also \(C^f\equiv1\bmod3\) since \(r\equiv1\bmod3\), so \(C\equiv1\bmod3\). If f>1, the odd geometric quotient \((C^f-1)/(C-1)>f\) would be a power of 3 dividing f by the standard 3-adic lifting formula. Impossible. Hence \(f=1\) and \(C=(r+1)/2\).

Since 5 is neither support nor external, the right residues from Section 6 are \(Y+2=3,\ X+2=4\bmod5\), i.e. \(X/2=1\bmod5\).

* If \(r\equiv2\bmod5\), then \(C\equiv4\bmod5\) is a residue and \(3^c\) is a nonresidue since c is odd. This contradicts \(3^c C^d\equiv X/2\equiv1\bmod5\).
* Therefore \(r\equiv3\bmod5,\ C\equiv2\bmod5\). The same left product forces d odd. Since \(r-1=2^{u-1}3^e\equiv2\bmod5\) is a nonresidue and e is odd, u is odd. Because \(C\equiv1\bmod4\), \(r=2C-1\equiv1\bmod8\), giving \(u-1\ge3\), and with u odd this implies \(u\ge5\). Thus \(r=1\bmod16\) and \(C=1\bmod8\). The odd exponents c,d give \(X/2=3^c C^d\equiv3\bmod8\), forcing \(v=2\) in \(X/2=2^v r^a-1\). But the right-prime congruence \(2^v=-1\bmod C\) now forces \(C\mid5\), i.e. \(C=5\), contradiction.

This proves the same fixed-external-prime obstruction in b=2, without any bound on a,v,r,m.

## Scope and verification

In combination with PR 207, odd m coprime to 5 now leaves only the right-single \(r\equiv1\bmod4,b=1\) branch. The algebraic and finite residue checks are isolated in Lean; the written argument uses the classical results named above, basic Pell theory and the earlier rank-six/reciprocity reduction. The complete proof is not claimed kernel-formalized or independently peer-reviewed. The result does not settle m divisible by 5, even m, or the general problem.
