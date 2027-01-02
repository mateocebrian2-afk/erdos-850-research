# One external prime: an unchanged support prime is mandatory

Continue [PR 225](../right_single_one_external_g4_closure/README.md), which forces \(g=2\) and rules out pure supporting prime factors for exactly one external prime \(p\ne5\) in the rank-six odd-m right singleton b=1. Use
\[
 v=2w,\quad a=2\eta+1,\quad Z=2^wr^\eta,\quad
 Z^2-1=mPQst,\quad X/2=rZ^2-1=P^cQ^d,\quad
 Y/2=r-1=2^uP^eQ^f.
\]
The right singleton prime is \(r\equiv1\bmod4,\ r\ge61\), \(w,\eta\) positive coprime integers; \(E=2|w-\eta|\) is nonzero and not a power of 2. Both 3 and 5 are supporting (left or center). The two base factors are coprime and nonsquare. As before:
* at left prime L, \(Z\equiv2^w\bmod L\);
* at center prime S, \(Z\equiv2^{w-\eta}\bmod S\).

## 1. Factor-size lemma, including eta=1

If 5 is left, w even and η odd, since 5 divides \(Z\pm1\). If 5 is center, \(w-\eta\) even, so w,η odd. In both cases η odd. Also w≥2: otherwise at either left prime L, \(Z=2\bmod L\), so any left prime in \(Z\pm1\) equals 3, impossible for two distinct left primes.

**Lemma.** In any base factor \(H=Z-1\) or \(Z+1\) containing only supporting primes, at least one of its prime valuations strictly exceeds the corresponding valuation in Y. At that prime the X and Y valuations must be equal.

Indeed, suppose every valuation in H is at most its Y valuation. Let \(L\) be the product of left powers and S the product of center powers in H (empty products are one). Then \(L\mid(r-1)/2^u,\ S\mid2r-1\), hence \(H=LS\le(r-1)(2r-1)\). For η≥3 this contradicts \(Z\pm1\ge 2r^3-1>(r-1)(2r-1)\).

For η=1 write \(K=2^{w-1}>1,\ Z=K(2r)\). As \(S\mid2r-1\), and S divides H, we have \(S\mid K-1\) for the minus factor and \(S\mid K+1\) for the plus factor. Thus for minus \(K\ge S+1\), and for plus \(K\ge S-1\). In the minus case \(2rK-1>(r-1)S\). In the plus case if S≥3, \(2rK+1\ge2r(S-1)+1>(r-1)S\); if S=1 this inequality is immediate since K≥2. Both violate \(H=LS\le(r-1)S\). This proves the strict valuation claim. An unequal pair of endpoint valuations has minimum equal to its gap valuation, so a gap valuation exceeding that in Y implies equal X and Y valuations.

Consequently, a one-external-prime right-singleton match has **at least one unchanged odd supporting valuation** outside the singleton. This conclusion is independent of the external prime's multiplicity. In fact the lemma holds for any number of external primes provided a base factor contains none.

## 2. Mixed positions: 3 left and 5 center

Here \(r=1\bmod3,\ r=3\bmod5\), \(w,\eta\) odd. Let the other left prime be C, and the other center prime s:
\[
 X/2=3^c C^d,\quad r-1=2^u3^eC^f,\quad X+1=5^i s^j,\quad Y+1=5^h s^k.
\]
Since w odd and \(2^w=\pm1\bmod C\), C cannot have residue 5 modulo8. The residue \(X/2=7\bmod8\) (v≥4) therefore forces \(C=7\bmod8\), c even, d odd. This C lies in minus by its odd 2-order. The center companion s must be 3 or 7 modulo8, and lies in minus since \(w-\eta\) even. The prime 3 lies in plus. Thus w≥3.

The external prime p must be in plus: if 5 is there too but p is absent, plus consists only of 3,5, making it square (residue 1 modulo8). If 5 is in minus and p also in minus, plus is a pure supporting-prime power, excluded by PR 225. Hence minus contains only supporting primes.

Both left odd parts are 3 modulo4, so \(e+f\) odd. As \(Z=\pm1\bmod5\), \(X/2\equiv r-1\equiv2\bmod5\), a nonresidue. Since c even,d odd, C is a nonresidue modulo5. Both 3,C are nonresidues, hence the Y odd part \(3^eC^f\) is a nonresidue too. To obtain the full \(r-1\), also a nonresidue, u must be even. If f odd, e even, both left halves have common squareclass C, contradicting PR 220's minus Pell descent (right halves r and \(rZ^2\) with Z even). Thus **f even, e odd, u even** and the C valuations in X and Y are unequal.

The p-free minus factor must have a valuation strictly greater than in Y by Section 1. Neither C nor s can provide it: C valuations differ, and s has odd X exponent j, even Y exponent k, whether s is 3 or 7 modulo8. The only possible prime is 5, so it lies in minus and we must have
\[
 Z-1=C^\alpha s^\beta 5^\delta,\quad Z+1=3^\gamma p^\ell,\quad
 i=h,\quad \delta>h .
\]
Since \(i=h\) excludes the independent residues 3,5 in the center (which require both X exponents odd and both Y even), s must be 7 modulo8. As 5 does not grow, s grows, so \(\beta=k\) even. Modulo8 of minus, \(\delta\) is even and \(\alpha\) odd. The unequal C valuations have min odd \(\alpha\), hence \(\alpha=d<f\), i.e. C decreases; consequently the 3 exponent grows, and \(\gamma=e\) odd. Therefore \(Z+1=3^e p^\ell\equiv1\bmod8\) implies \(p\equiv3\bmod8,\ \ell\) odd. Its residue modulo5 is 2 (because 5 in minus); with e odd, p must be a quadratic residue modulo5.

We can make the equal-5 exceptional case even more explicit. Since \(i=h\), the center identity divided by \(5^h\) gives
\[
 2r C^\alpha s^\beta 5^{\delta-h}\,3^e p^\ell
   = s^k(s^{j-k}-1),
\]
and \(\delta>h\) implies \(s^{j-k}=1\bmod5\). The exponent \(j-k\) is odd, so \(s=1\bmod5\). Also \(X+1\equiv1\bmod3\) since \(r=1\bmod3,\ Z=-1\bmod3\), and its 5 exponent h even and s exponent j odd yield \(s=1\bmod3\). Thus \(s\equiv31\bmod120\). The position of 5 gives \(4\mid w-\eta\).

**All 3-left,5-center configurations are now excluded except the exact form above**, where 5 is unchanged but its gap valuation is strictly higher and even. In particular 5 cannot be in plus, nor can the external prime be in minus, nor can the pure external factor occur in this mixed placement.

## 3. Mixed positions: 5 left and 3 center

Here \(r=1\bmod5,\ r=-1\bmod3\), w even, η odd. Write
\[
 X/2=C^c5^d,\quad r-1=2^u C^e5^f,\quad X+1=3^i s^j,\quad Y+1=3^h s^k.
\]
The center companion s cannot be 5 modulo8 (its 2-order has 2-part4 but \(w-\eta\) odd and \(Z=\pm1\)), hence s=7 modulo8 and belongs to minus. Prime 3 lies in plus. Since X left odd part is 7 modulo8 and contains 5, C=3 or 7 modulo8, c odd, d odd if C=3 and d even if C=7. Y odd part 3 modulo4 gives e odd. With w even, C belongs to minus (its 2-order has 2-part at most2); w=2 would give \(C\mid3\), impossible since 3 center. Thus w≥4.

If 5 in plus, w=2 modulo4, w≥6. Without p also in plus, that factor contains only 3,5 and is square. If 5 in minus, plus would be pure 3 without p, excluded. Therefore p is in plus and minus contains only supporting primes.

We have \(X/2=rZ^2-1\equiv1\bmod3\). From \(C^c5^d\equiv1\bmod3\) and c odd, \(C\equiv(-1)^d\bmod3\). Since r−1=1 modulo3 and e odd, \(2^u C^e5^f\equiv(-1)^{u+d+f}=1\bmod3\). If d and f had the same parity, u would be even and the left halves would have common squareclass (C or 5C), forbidden by the Pell descent. Thus **u odd and d,f opposite parity**, so the 5 valuations differ. The center s X exponent j odd, Y exponent k even (residues7,3) also differ. Hence the p-free factor lemma forces the only remaining possibility, an unchanged C:
\[
 c=e\text{ odd},\qquad \alpha=\nu_C(Z-1)>e.
\]
The left X odd part exceeds the Y odd part, so d>f: 5 grows and its gap exponent is f. If 5 is in minus (w divisible4), the product \(Z-1=C^\alpha5^f s^\beta\) is 7 modulo8. If C=7 then d even,f odd, and residue is 5 or 3, impossible. Therefore C=3 modulo8, d odd,f even; modulo8 gives \(\alpha\) even,\(\beta\) odd, so s decreases, and 3 grows with even gap exponent. If 5 is in plus (w=2 modulo4), minus is \(C^\alpha s^\beta\). For C=3 it likewise forces \(\alpha\) even,\(\beta\) odd; for C=7 only \(\alpha+\beta\) odd is forced.

**Every surviving 5-left,3-center configuration thus has u odd, C unchanged with strict surplus of gap valuation, 5 growing, and p in plus.** In particular no pure external factor occurs in either mixed placement.

## 4. Pure external factor: only same-position 3 and 5

PR 225 shows that any pure external base factor must be prime. A pure external factor cannot occur in either mixed placement by Sections 2–3. In the equal-position cases at least one center prime lies in minus: if 5 is left, center 7 must occur (no center 5 modulo8) and its order is odd; if 5 center and 3 center, the prime 3 lies in minus since w−η even. Hence the only possible pure factor is \(Z+1=p\), with all four supporting primes in \(Z-1\).

If 3,5 are left, \(4\mid w\) because 5 in minus. If 3,5 are center, \(4\mid w-\eta\), and both left primes have odd 2-order, hence residues 1 or 7 modulo8. Moreover both centers grow: each is a nonresidue modulo r by quadratic reciprocity from r=−1 modulo3 and r=3 modulo5, while both left primes are residues modulo r (r=1 modulo each). The factor \(Z-1=-1\bmod r\) is a residue since r=1 modulo4. Thus the sum of the gap exponents at 3,5 is even. Each of these exponents is odd exactly when that center decreases (X exponent odd, Y even). Both cannot decrease since X+1>Y+1, so both grow.

These are unbounded structural restrictions, not a proof of impossibility of all the remaining g=2 patterns. The equal 5 or C valuation in mixed positions, and the unchanged prime forced in any p-free factor, give the next precise targets. New finite and size lemmas are checked separately in Lean; the full inherited classical inputs are not claimed kernel-formalized.
