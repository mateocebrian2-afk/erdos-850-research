# Two external primes: left singleton reduced to g=2, with opposite external factors

Continue [PR 233](../right_single_one_external_center_closure/README.md) under the prior exact-six support and odd-m reduction. We now allow **exactly two distinct external primes**. Treat the left-singleton pattern, for which PRs 207, 220, 224 give
\[
 X=2r,\quad Y=2^{u+1}r^b,\quad
 r+1=2^v3^c C^d,\quad 2^u r^b+1=3^e C^f,\quad
 X+1=s^i t^j,\quad Y+1=s^k t^h .
\]
Here r,C,s,t,3 are distinct odd supporting primes, r=7 modulo8, r=−1 modulo3, r=1 modulo5, b odd, u even, v odd, and \(5\) is external. Both odd right parts are 1 modulo4. Since the starts agree modulo5, \(4\mid u\). PR 206 excludes a square Y+1 and forces all four other odd supporting primes to have positive quadratic character modulo r; PR 207 excludes a square Y right half. No exponent bound is assumed.

## 1. Strong squareclass and parity restrictions, independent of external count

Both right halves are 2 modulo5 (since r=1 and the starts agree). Therefore the odd part \(3^c C^d\), after removing \(2^v\) with v odd, is a quadratic residue modulo5; \(3^e C^f\) is a nonresidue. The latter is 1 modulo8 since \(4\mid u\). Combine these facts with both odd parts 1 modulo4:
* If C=1 modulo4, c,e even. The two opposite characters force C a nonresidue modulo5, d even, f odd. The Y residue 1 modulo8 forces C=1 modulo8.
* If C=3 modulo4, the Y nonsquare and residue 1 modulo4 force e,f odd. Its negative character modulo5 makes C a residue modulo5; the positive X character then forces c,d even. The Y residue 1 modulo8 forces C=3 modulo8.

In both cases c,d are even and f odd. Consequently
\[
 \boxed{r+1=2R^2,\quad R=2^{(v-1)/2}3^{c/2}C^{d/2}.}
\]
As r=7 modulo8, R even and v≥3. Now \(X+1=2r+1=4R^2-1=(2R-1)(2R+1)\). These coprime odd integers exceed one and each is a pure power of a distinct center prime. The earlier nonsquare Y center restriction allows center residues only \(\{1,7\}\) or \(\{7,7\}\) modulo8. If v=3 then \(2R=4\bmod8\) and its neighbors are 3 and 5 modulo8, impossible from those center residues. Hence v≥5 and \(2R=0\bmod8\), so rename the center primes by \(2R-1=s^i,\ 2R+1=t^j\), where s=7 modulo8 and i odd. We also show t=1 modulo8. Otherwise t=7 modulo8 and j even (the plus neighbor is 1 modulo8); nonsquare Y center then forces k,h both odd. Since both centers are 3 modulo5, the X center character and j even give \((s/5)=-1\); the Y center character and k,h odd give \((t/5)=1\). Hence \(t^j=1\bmod5\) because j even and t a residue modulo5. But \(t^j=2R+1\) would imply 5 divides R, impossible. Therefore
\[
 \boxed{2R-1=s^i,\quad 2R+1=t^j,\quad s=7\bmod8,\quad t=1\bmod8,\quad i\text{ odd}.}
\]
The Y center residue 1 modulo8 requires k even; its nonsquareness forces h odd. Moreover \(Y+1=2\bmod3\) since b odd,u even,r=−1 modulo3. As k even and h odd, t=−1 modulo3. Since \(3\mid R\), \(t^j=2R+1=1\bmod3\) then forces j even. Also both centers are 3 modulo5, so t is a nonresidue modulo5 from the Y expression (k even,h odd), and s is a nonresidue modulo5 from the X expression (i odd,j even). Since \(t^j=2R+1\) cannot equal 1 modulo5 (R coprime to 5), we must have j=2 modulo4, \(R=-1\bmod5\), and both s,t are −1 modulo3 and nonresidues modulo5.

**Thus both center primes have opposite exponent parities between X and Y, as does C on the right. Only the supporting prime 3 can ever have equal exponents**, and this requires C=1 modulo8. These statements hold for arbitrary external content.

## 2. Equal singleton exponents b=1 are impossible with two external primes

Now \(D=2r(2^u-1)\) with \(4\mid u\). The odd prime factors of \(L=2^u-1\) include \(3,C,s,t,5,q\) (where q is the second external prime) and possibly r itself, hence exactly six or seven distinct primes. The primitive-divisor theorem of Bang–Zsigmondy (exception for base 2 at order 6) gives \(\tau(u)-1-\mathbf1_{6\mid u}\le7\), where \(\tau\) is divisor count. Write \(u=2^a m\), a≥2, m odd. If m=1, every odd prime of L is 3,5 or 1 modulo8, contradicting s=7 modulo8. If m>1 and 3 does not divide m, \(\tau(u)\le8\) gives m prime and a=2 or 3. If 3 divides m, \(\tau(u)\le9\) allows only u=12,24,36. Thus we need \(u=4\ell\) or \(8\ell\) for an odd prime \(\ell\), or u=36.

* For u=12 there are only four odd primes. For u=36 there are eight distinct odd primes \(3,5,7,13,19,37,73,109\), too many.
* For u=24, \(L=3^2\cdot5\cdot7\cdot13\cdot17\cdot241\). None of these primes is r=71 modulo120, so r is absent and all six must be the four support plus two external primes. The residue-7 center prime necessarily is s=7. Its gap valuation is one, its X exponent odd and Y even, so i=1. From \(2R-1=7^i=7\) we get R=4, r=31, incompatible with r=−1 modulo3.
* For u=8ℓ, ℓ>3, the seven distinct nontrivial divisors of u all have distinct primitive primes, so L has exactly seven, and r must occur. Both r and s are 7 modulo8, hence their orders of 2 are odd and greater than one, necessarily ℓ. They would be two different primes of exact order ℓ, in addition to the primitives of the other six orders, giving at least eight primes, impossible.
* For u=4ℓ, ℓ>3, all odd primes except 3 and 5 have order for 2 divisible by ℓ and hence are 1 moduloℓ. In particular s,t=1 moduloℓ. From \(2r+1=X+1\equiv1\bmod\ell\) we get \(r=\ell\) (r prime). This is impossible because the two odd center primes s,t both divide \(2r+1\) and are each less than r (each is at most \((2r+1)/3<r\)), yet both 1 modulo r.

Consequently b>1 in any two-external left singleton.

## 3. Factor-size and nonsquare lemmas for unequal exponents

Write
\[
 g=\gcd(u,b-1),\quad u=gw,\ b=1+g\eta,\quad
 Z=2^w r^\eta,\quad \gcd(w,\eta)=1
\]
with g even, w,η positive. Then \(D=2r(Z^g-1)\), and \(Z^g-1\) has exactly six distinct odd primes \(3,C,s,t,5,q\), because \(b>1\) ensures r does not divide \(Z^g-1\). Since \(Z-1=-1\bmod r\) is a nonresidue, whereas all supporting primes other than r and also 5 are residues modulo r, q occurs in \(Z-1\) to odd valuation and is the external nonresidue.

The resonance w=η=1 cannot occur: it gives \(Y+1=(2r)^{g+1}+1\), \(X+1=2r+1\); a primitive prime of \((2r)^{2(g+1)}-1\) of order \(2(g+1)>2\) divides Y+1 but not X+1.

**Factor-size lemma.** Any base factor \(H=Z-1\) or \(Z+1\) supported entirely on common primes must contain a prime whose gap valuation exceeds the corresponding X valuation, thus unchanged between X and Y. The only possible such prime is 3 by Section 1.

Indeed if all H valuations were at most their X valuations, write H=L S, with L the product of right powers and S the center powers. Then \(L\le(r+1)/2^v,\ S\mid2r+1\). For η≥2 the size \(Z-1\ge2r^2-1>(r+1)(2r+1)/2^v\) contradicts this. For η=1 write \(K=2^{w-1}>1,\ Z=2rK\). Since \(S\mid2r+1\) and S divides H, minus gives \(S\mid K+1\), plus \(S\mid K-1\). In the minus case S≥3 implies \(Z-1\ge2r(S-1)-1>(r+1)S\); if S=1 the bound is immediate. The plus case gives \(Z+1\ge2r(S+1)+1>(r+1)S\). In both cases contradiction with H≤(r+1)S.

The same conclusion holds for a support-only \(Z^2+1\), or for either
\[
 F_-=(Z^\ell-1)/(Z-1),\quad F_+=(Z^\ell+1)/(Z+1)
\]
for any odd prime \(\ell\ge3\), because the latter are at least \(Z^2-Z+1\), which exceeds the product of all small-X support powers \((r+1)(2r+1)/2^v\). In particular a support-only one of these factors must contain 3 (with gap valuation surplus).

**Nonsquare lemma.** \(Z+1\) is never square. If \(Z+1=A^2\), the two even factors \(A-1,A+1\) have gcd2 and product \(2^w r^\eta\). The valuation-one factor must contain the odd prime r (otherwise it is 2, forcing A=3 and no r), so their difference gives \(r^\eta=2^{w-2}\pm1\). If η odd>1, the odd geometric quotients exclude a power of2 in either \(r^\eta\pm1\); if η even, the minus factorization into \(r^{\eta/2}\pm1\) forces r=3, and \(r^\eta+1=2\bmod8>2\) is not a power of2. If η=1 then r=7 modulo8 and r≥7 force \(r=2^{w-2}-1\), so r+1 is a power of2, contrary to its two odd supporting primes. (For w=1,2, no such square can exist by the 2-adic factorization or residues directly.)

## 4. Force g=2

The primitive-divisor count gives \(\tau(g)\le6\): each nontrivial divisor has a distinct primitive odd prime of order that divisor, disjoint from \(Z-1\), and the base Z≥2r≥14 has no exceptions for these orders. The possible even g are powers of2 up to32, \(2\ell,4\ell,2\ell^2\) for odd prime \(\ell\).

If \(8\mid g\), the two pairwise coprime factors \(Z^2+1,Z^4+1\) have primes 1 modulo4. q is in neither (since q in Z−1). There are at most two supporting primes 1 modulo4 (s and 3 are 3 modulo4). A factor without 5 cannot be a pure supporting-prime power: by Lebesgue's square-plus-one theorem it is not a proper power, and it exceeds every supporting prime (all divide r+1 or 2r+1 or equal r). It therefore needs at least two supporting primes. A factor containing 5 requires at least one further supporting prime by the same theorem and since it exceeds 5. Thus the two disjoint factors together require at least three, impossible.

For \(g=2\ell^2\) the four distinct primitive orders \(\ell,\ell^2,2\ell,2\ell^2\) have to be supplied by C,s,t, since q has order one for Z, 3 has order at most two and 5 at most four. Impossible. For \(g=4\ell\) the three primitive primes of orders \(\ell,2\ell,4\ell\) must be C,s,t, leaving \(Z^2+1\) (order four) with only 5 possible, again impossible by Lebesgue.

For \(g=2\ell\), u divisible4 forces w even, η odd. Thus 5 lies in a base factor, and q lies in minus. The two coprime primitive quotient factors \(F_-,F_+\) can contain an external prime only through overlap with the corresponding base factor; this overlap prime must equal \(\ell\) (LTE, or reducing the geometric sum modulo a divisor of the base factor). Since \(\ell\) is prime and the external primes distinct, at most one quotient contains an external prime. If \(\ell\ne3\), the other support-only quotient cannot contain 3, since 3 is in a base factor and only \(\ell\) can overlap. This contradicts the factor-size lemma. If \(\ell=3\), both quotients are support-only and at most one can contain 3, same contradiction.

It remains to exclude g=4. The factor \(F=Z^2+1\) cannot be support-only, since 3 cannot divide it (order four), contrary to the factor-size lemma. Thus F contains 5, forcing w odd (as \(r=1\bmod5\)). The plus factor has neither external prime, so must contain 3 with surplus. Its congruence \(Z=2^w r^\eta=-1\bmod3\) implies η even. Consequently w≠1, since at the right prime C we would have \(Z=2\bmod C\), hence \(C\mid2^4-1=15\), impossible. So w≥3.

For C=3 modulo8, the X and Y 3-exponents have opposite parity, making surplus impossible. For C=1 modulo8, both C and t are 1 modulo8. The residue-7 center s is in minus (its 2-order odd, and η even gives \(Z=2^{w-\eta}\) there). Thus F contains 5 and at least one of C,t, while plus contains 3 and at least one of C,t (if plus pure3, its residue 1 modulo8 would make it square). Therefore F and plus each contain exactly one of C,t. If C is in plus, the residue 1 of plus forces the 3-gap exponent even and nonsquareness forces the C-gap exponent odd. But the X C exponent d is even and Y f odd; an odd minimum means C decreases, so 3 must grow (the Y right part is larger), contradicting that 3 is unchanged. If C is in F instead, \(F\equiv1\bmod8\) makes the 5-exponent even, and nonsquareness forces the C-gap exponent odd. The same contradiction follows. Thus g=4 impossible.

We have proved \(g=2\).

## 5. With g=2 the two external primes must lie in opposite base factors

Here \(w=u/2\) even, η odd. 3 and the residue-7 center s lie in plus: for s, \(Z=-2^{w-\eta}\bmod s\) and its 2-order is odd, so \(Z=-1\); for 3 the same follows directly. The external q is in minus.

Suppose 5 also in minus, i.e. \(4\mid w\). Then plus is support-only and 3 must be unchanged with surplus, which requires C=1 modulo8. Both C and t are 1 modulo8, so the residue 1 of plus with primes 3 and s forces the 3 and s exponents in the gap even. The center s therefore decreases (its X exponent odd, Y even), and t grows. Its gap exponent is the X exponent j, which is even. Likewise the unchanged 3 makes C grow; its gap exponent is d, even. Thus every supporting valuation in plus is even. It is a square, contradicting Section 3.

Hence \(5\mid Z+1\) and \(w=2\bmod4\). Since \(r^\eta=2^{-w}\bmod q\) and w even, η odd, r is a quadratic residue modulo q. But q is a nonresidue modulo r with r=3 modulo4, forcing \(q=3\bmod4\) by reciprocity. Its valuation in minus is odd, as already proved.

If minus is a pure \(q^\ell\), in fact \(\ell=1\). Otherwise \(\ell\) odd>1, and \(q^\ell+1=2^w r^\eta\). A primitive odd divisor of order \(2\ell\) is distinct from any odd prime dividing q+1, so q+1 must be a power of two (only one odd prime r available). Hence q+1=2^w by oddness of \(\ell\). Since w even, a Mersenne prime \(q=2^w-1\) would force w=2 and q=3, impossible for an external prime.

**Conclusion.** Every remaining rank-six odd-m left-singleton match with exactly two external primes satisfies
\[
 \boxed{
 b>1,\quad \gcd(u,b-1)=2,\quad u=2w=4\bmod8,\quad b=2\eta+1=3\bmod4,
 \quad 5\mid Z+1,\quad q\mid Z-1,\quad q=3\bmod4 .
 }
\]
Both centers have differing endpoint exponents, the X right odd part is square, and \(r=2R^2-1\) with \(R\) as in Section 1. No bound on w,η,r or q is used. The residual two-base-factor case and the right-singleton two-external case remain open. The written proof uses classical Bang–Zsigmondy, Lebesgue and prior structural reductions; new arithmetic and parity implications have Lean checks.

## 6. Remove w=2 and give the remaining parity charts

At C, \(r=-1\bmod C\), and \(Z^2-1\) divisible by C implies \(2^{2w}=1\bmod C\). If w=2 this gives \(C\mid15\), impossible because 3 supports the other right prime and 5 is external. Thus
\[
 \boxed{w\ge6,\quad u\ge12.}
\]
In the remaining case w=2 modulo4, \(\eta\) odd, both center primes 1 or 7 modulo8, the external q lies in minus with odd gap exponent and only C (if C=1 modulo8) or t (residue1) can accompany it. Indeed 3,s are in plus; if C=3 modulo8, the even w kills the 2-part of the order of 2 modulo C, so \(2^w=1\bmod C\) from \(2^{2w}=1\), and hence \(Z=-1\bmod C\). The residue 7 modulo8 of minus thus forces \(q\equiv7\bmod8\).

Let \(\alpha,\gamma,\beta,\delta,k_5\) denote the gap valuations at 3,C,s,t,5 respectively, taking an exponent as zero when discussing a base factor not containing its prime. With w≥6, plus is 1 modulo8.

* **C=3 modulo8.** Both right primes and s lie in plus. Modulo8 of plus gives \(\alpha+\gamma+\beta\) even and \(k_5+\beta\) even. The two right exponents cannot both decrease (both would give odd minima and make the Y right part smaller). If \(\beta\) even, s decreases, t grows with its even X exponent as gap valuation; both right gap valuations must be even, and \(k_5\) even. Plus would be square. Hence \(\beta,k_5\) odd, s grows, and exactly one right prime decreases while the other grows.
* **C=1 modulo8.** The same residue comparison, with C and t residue1, gives \(\alpha,\beta,k_5\) all of the same parity. If odd, s grows and \(\alpha\) odd with both 3 endpoint exponents even implies \(c=e\) and \(\alpha>c\); C grows. If even, s decreases and t grows with even X exponent. For plus not to be a square, C must lie in plus with odd gap valuation, so C decreases and 3 grows.

These are unbounded residual growth charts, with no assertion of closure of the final g=2 configuration.
