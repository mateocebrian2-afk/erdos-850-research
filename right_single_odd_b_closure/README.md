# Rank-six odd multiplier: the valuation-one singleton endpoint has prime exponent one

Continuation of [PR 220](../right_single_b1_one_five_pell_closure/README.md).
Under the existing exact-six-support, odd-gap-multiplier reduction, take the right singleton pattern
\[
 X+2=2^{v+1}r^a,\quad Y+2=2r^b,\quad
 X/2=2^v r^a-1=3^c C^d,\quad
 Y/2=r^b-1=2^u3^e C^f.
\]
Sections 1–5 treat \(r\equiv1\bmod4\), \(b>1\); Section 6 eliminates all \(r\equiv3\bmod4\). The conclusion below is independent of the number and multiplicities of external gap primes.

**Theorem.** In conjunction with [PR 209](../right_single_external_five/README.md), the only possible right-singleton pattern has \(r\equiv1\bmod4\), \(b=1\), for every odd multiplier.

## 1. Inherited reductions, with no restriction on external primes

PR 209, Sections 4–5, gives \(r\equiv1\bmod12,\ r\ge13\), \(v\) even, \(u,v\ge2\), \(b\) an odd prime, and the two left odd primes 3 and C. Its proof uses the classical prime-power Pell exclusion for the center and Bang–Zsigmondy. In particular 5 is not a support prime, and by PR 209 it divides the gap. This implies
\[
 2^v r^a\equiv r^b\bmod5,\qquad r^b\bmod5\in\{2,4\},
\]
because the right endpoints of a triple avoiding zero modulo 5 are 3 or 4 modulo 5. Also both left odd parts are 3 modulo 4 by crossed reciprocity.

If \(b>3\), the cyclotomic factor has no overlap with 3, giving
\[
 r-1=2^u3^e,\qquad C^f=1+r+\cdots+r^{b-1}.
\]
The only square geometric sums for base \(r>1\) and length greater than two in [Ljunggren's 1943 theorem, Sats 1 p.17](https://msleziak.com/temp/Ljunggren.pdf) are (base,length)=(3,5),(7,4). Since \(r\ge13\), **f is odd**. Hence \(C^f\equiv b\bmod4\) implies \(C\equiv b\bmod4\). Also \(C^f\equiv1\bmod r\).

## 2. Eliminate b>3, first for r=2 or 3 modulo 5

Write \(r_5=r\bmod5\). The restriction \(r^b\bmod5\in\{2,4\}\) and odd b imply \(r_5\in\{2,3,4\}\).

* \(r_5=2\): necessarily \(b\equiv1\bmod4\), \(r^b\equiv2\bmod5\). The geometric-sum identity gives \(C^f\equiv1\bmod5\), so \(C\equiv1\bmod5\) (f odd). The X left product is 1 modulo 5, forcing \(3^c\equiv1\bmod5\), hence c even. But \(C\equiv b\equiv1\bmod4\) and \(3^c C^d\equiv3\bmod4\) require c odd.
* \(r_5=3\): necessarily \(b\equiv3\bmod4\), \(r^b\equiv2\bmod5\). Here \(C^f\equiv3\bmod5\); f odd implies C is a quadratic nonresidue modulo 5. Since 3 is also a nonresidue, \(3^cC^d\equiv1\bmod5\) requires \(c+d\) even. Yet \(C\equiv b\equiv3\bmod4\) and the left product 3 modulo 4 require \(c+d\) odd.

These contradictions do not depend on the exponents a,v or the size order of X,Y.

## 3. Eliminate b>3, r=4 modulo 5

Now \(r^b\equiv4\bmod5\), and the quotient gives \(C^f\equiv1\bmod5\), hence \(C\equiv1\bmod5\). Since \(3^cC^d\equiv3\bmod5\), \(c\equiv1\bmod4\) is odd.

### a even

Set \(A=2^{v/2}r^{a/2}>2\). The coprime odd integers \(A-1,A+1\) have exactly the two prime factors 3,C between them, so they are respectively pure powers in some order. We have \(C^f\equiv1\bmod r\) and f odd. Therefore \(C^d\not\equiv-1\bmod r\): raising such a congruence to f would give \(1=-1\) modulo the odd prime r. As \(A\equiv0\bmod r\), necessarily \(C^d=A+1,\ 3^c=A-1\).
But modulo 5, \(C^d\equiv1\), \(3^c\equiv3\); this gives \(C^d-3^c\equiv-2\bmod5\) instead of +2. Contradiction.

### a odd

As \(r\equiv-1\bmod5\) and \(2^v r^a\equiv r^b\bmod5\), we have \(2^v\equiv1\bmod5\), hence \(4\mid v\). The X left product is thus 7 modulo 8. Since c is odd, this forces \(C^d\equiv5\bmod8\), i.e. d odd and \(C\equiv5\bmod8\). In particular C is 1 modulo 4; the Y odd left part is 3 modulo 4, so e is odd. From \(r-1=2^u3^e\equiv3\bmod5\), with e odd, we get u even by quadratic characters modulo 5.

Thus \(c,e,d,f\) are all odd, u and v even, and a,b odd. Both left halves have squarefree part \(3C\):
\[
 X/2=3C\,y_X^2,\quad Y/2=3C\,y_Y^2.
\]
Put \(R=r^{\min(a,b)}>1\) and
\[
 x_Y=r^{(b-\min(a,b))/2},\qquad
 x_X=2^{v/2}r^{(a-\min(a,b))/2}.
\]
These positive coordinates are coprime because one r-exponent vanishes, and \(x_X\) is even whereas \(x_Y\) is odd. Both satisfy
\[
 R x_i^2-3C\,y_i^2=1.
\]
This contradicts the fully Lean-formalized `minus_coprime_mixed` descent from PR 220. Note that neither a≥b nor a≤b is required.

## 4. Eliminate b=3

The only changed cyclotomic identity is
\[
 r-1=2^u3^{e-1},\qquad r^2+r+1=3 C^f ,
\]
where \(e\ge2\) by LTE at 3. The 3-adic valuation of \(r^2+r+1\) is exactly one for \(r\equiv1\bmod3\).

### First, f is odd without any assumption beyond these identities

If f were even, write \(z=C^{f/2}\), \(t=(2r+1)/3\). Then \((2z)^2-3t^2=1\). As in PR 209 Section 5, use the standard positive Pell solutions \(T_n+U_n\sqrt3=(2+\sqrt3)^n\). More explicitly, their exhaustiveness follows by multiplying a positive solution by \(2-\sqrt3\), which decreases the positive first coordinate until \((2,1)\); the norm remains one. As \(T_n=2z\) is even, n is odd, \(n=2k+1\) with \(k\ge1\) because \(r>1\). Expanding the norm gives
\[
 U_{2k+1}-1=2U_kT_{k+1},\qquad r-1=3U_kT_{k+1}.
\]
So \(T_{k+1}\) is supported on 2 and 3. However \(T_n\equiv2^n\bmod3\) and \(T_{n+2}\equiv-T_n\bmod4\) with \(T_0=1,T_1=2\). Neither 3 nor 4 divides \(T_n\); for \(n\ge2\), \(T_n\ge7\), impossible. Thus f odd. This is precisely the earlier Pell subargument but its premises hold regardless of which residue modulo 5 occurs.

Since \(r\equiv1\bmod4\), \(3C^f=r^2+r+1\equiv3\bmod4\), hence \(C\equiv1\bmod4\) and c,e odd. The only possible \(r\bmod5\) are 3 or 4 (cubing gives 2 or 4).

* \(r\equiv3\bmod5\): \(C^f\equiv1\bmod5\), hence \(C\equiv1\bmod5\). Since the X left product is 1 modulo5, c is divisible by 4, contradicting c odd.
* \(r\equiv4\bmod5\): \(C^f\equiv2\bmod5\), hence C is a quadratic nonresidue modulo 5. The X left product is 3 modulo 5, a nonresidue. Since c is odd, d must be even. Thus \(3^c C^d\equiv3\bmod8\) and v=2. The gap congruence \(2^v r^a\equiv r^3\bmod5\) now forces a even.

Again set \(A=2r^{a/2}\). Because \(r\equiv1\bmod4\), \(A\equiv2\bmod8\). The coprime factors \(A\pm1\), each greater than one, are powers of 3 and C. As c odd and d even their residues force \(3^c=A+1,\ C^d=A-1\). Modulo r we have \(3^c=1,\ C^d=-1,\ 3C^f=1\). Raising the last equation to d gives \(3^d=(-1)^f=-1\bmod r\), since f odd. Now raise \(3^d=-1\) to c and \(3^c=1\) to d: the same \(3^{cd}\) becomes both -1 and 1 mod r. Impossible.

## 5. Stronger result: eliminate b=2 as well

Retain \(r\equiv1\bmod4\) and set \(b=2\). PR 209 Sections 6–7 establish that \(r\ne5\) and that 5 is external. The center cannot be divisible by 3 (since \(2r^2-1\equiv1\bmod3\)), so 3 is a left prime. Again use
\[
 2^v r^a-1=3^c C^d,\qquad
 r^2-1=2^u3^e C^f
\]
with both odd left parts 3 modulo 4. In all cases \(r^2\equiv4\bmod5\) because \(2r^2\) must be 3 or 4 modulo 5 and r is not 5. Hence \(r\equiv2,3\bmod5\), and \(3^c C^d\equiv3\bmod5\).

### 5.1. The case r=1 modulo 3

The right endpoint congruence modulo 3 gives v even. The external-5 congruence \(2^v r^a\equiv r^2\bmod5\) then forces a even (r is a nonresidue and \(2^v\) is a square modulo5). Since \(r+1\) has valuation one at 2 and is greater than 2, its odd prime must be C, not 3. Thus
\[
 r-1=2^{u-1}3^e,\qquad r+1=2 C^f .
\]
Reducing \(2^v r^a-1\) modulo C, using even a, gives \(2^v\equiv1\bmod C\). If v=2 then C divides 3, impossible. Therefore \(v\ge4\), and
\[
 3^c C^d\equiv7\bmod8.
\]

**f odd, r=2 modulo 5.** We have \(C^f\equiv4\bmod5\), so \(C\equiv4\bmod5\). The X left product is 3 modulo5, a nonresidue, forcing c odd. As \(3^cC^d\equiv7\bmod8\), d is odd and C is 5 modulo8. Hence \(C\equiv1\bmod4\), e odd from the Y odd part. From \(2^{u-1}3^e=r-1\equiv1\bmod5\) we get u even. The left halves both have squareclass 3C, and the right halves are \(2^v r^a,r^2\) with even a,v. Normalize the latter by \(R=r^2\) and coordinates \(x_Y=1,\ x_X=2^{v/2}r^{(a-2)/2}\) (a is a positive even integer). The minus-form mixed-parity descent of PR 220 contradicts the two norm equations.

**f odd, r=3 modulo 5.** Now \(C^f=(r+1)/2\equiv2\bmod5\), so C is a nonresidue modulo5. Since \(3^c C^d\equiv3\bmod5\), c+d is odd. If \(C\equiv1\bmod4\), c odd and d even by \(3^cC^d\equiv3\bmod4\); the product is 3 modulo8, a contradiction. Otherwise \(C\equiv3\bmod4\), and \(r+1=2 C^f\) implies \(r\equiv5\bmod8\), so \(u=3\). The Y odd part \(3^e C^f\equiv3\bmod4\) requires e even. But \(r-1=2^{u-1}3^e\equiv2\bmod5\) is a nonresidue, while \(u-1=2\) and e even make the product a square. Contradiction.

**f even.** Put \(Z=C^{f/2}\), so \(r=2Z^2-1\equiv1\bmod8\). The Y odd part requires e odd, and
\[
 (Z-1)(Z+1)=C^f-1=2^{u-2}3^e.
\]
Here \(Z>3\), since C is an odd prime distinct from 3 and 5. The factor with 2-adic valuation one exceeds two, so it contains all of the 3-power. The other is a pure power of 2. Thus either \(Z+1=2\cdot3^e\) and \(3^e-1\) is a power of 2, or \(Z-1=2\cdot3^e\) and \(3^e+1\) is a power of 2. Since e odd, the geometric or alternating geometric quotient is odd and exceeds one if e>1. Hence e=1, and \(Z=5\) or 7. The former gives composite \(r=49\); the latter gives \(r=97,C=7,f=2\).

In this last pair, \(3^c7^d\equiv7\bmod8\) forces c even and d odd. Set \(A=2^{v/2}97^{a/2}\), so \(A\equiv0\bmod4\) and \(A^2-1=3^c7^d\) with both factors \(A\pm1>1\). Modulo 4 the factor \(A-1\) is 3 whereas \(3^c=1\), so \(7^d=A-1\), giving \(7^d\equiv-1\bmod97\). As \(2\cdot7^2\equiv1\bmod97\), raising to the power d shows \(2^d\equiv1\bmod97\). But \(2^{24}\equiv-1\bmod97\); raising this to the odd power d contradicts \(2^d\equiv1\). This finishes \(r\equiv1\bmod3\).

### 5.2. The case r=-1 modulo 3

The odd prime 3 divides \(r+1\). If \(r-1\) were a power of 2, r≥13 would imply \(r-1\ge16\); the odd part of \(r^2-1\) would then be \((r+1)/2\equiv1\bmod4\), contrary to reciprocity. Therefore \(r-1\) also has an odd prime, necessarily C; disjoint supports of the two neighboring factors give
\[
 r+1=2\cdot3^e,\qquad r-1=2^{u-1} C^f.
\]

**r=3 modulo 5.** Here \(3^e\equiv2\bmod5\), so \(e\equiv3\bmod4\) is odd. Then r is 5 modulo8 and u=3. Modulo5 the second relation gives \(C^f\equiv3\bmod5\), so f odd and C a nonresidue modulo5. The Y odd part \(3^e C^f\equiv3\bmod4\) forces \(C\equiv1\bmod4\). Thus c is odd as well. Since \(3^c C^d\equiv3\bmod5\), d is even. This makes the X product 3 modulo8, hence v=2 in \(2^v r^a-1\equiv3\bmod8\). But \(r\equiv1\bmod C\) makes \(2^v\equiv1\bmod C\), so C divides 3, impossible. (No parity assumption on a or v was needed before this inference.)

**r=2 modulo 5.** In this case \(3^e\equiv4\bmod5\), hence \(e\equiv2\bmod4\). Write \(h=e/2\), which is odd. We have
\[
 3^e-1=(3^h-1)(3^h+1)=2^{u-2}C^f.
\]
For h odd, \(3^h-1\equiv2\bmod8\), and \(3^h+1\equiv4\bmod8\). If h>1, the minus factor exceeds 2 so contains the unique odd prime C, hence the plus factor is a power of 2. But \(3^h+1=4(3^{h-1}-3^{h-2}+\cdots-3+1)\), with an odd factor exceeding one. Contradiction. Thus h=1, e=2, r=17 and \(r-1=16\), contradicting that C divides \(r-1\). This closes b=2 in full.

**Strengthened theorem.** Under the rank-six odd-m right-singleton reduction, \(r\equiv1\bmod4\) now forces \(b=1\) without any restriction on external prime divisors. No finite height, exponent, or multiplier cutoffs are used.

## 6. Eliminate the entire r=3 modulo 4 right-singleton branch

PR 209 Section 3 gives \(r\ne3\), \(a,b,v\) even, left primes \(3,C\), \(5\) external, and both left odd parts 3 modulo 4. We remove all such configurations without a bound on external prime content.

Since \(r^b\bmod5\in\{2,4\}\) and b even, the square residue must be 4. Thus \(r\equiv2,3\bmod5\) and \(b\equiv2\bmod4\). If b>2, choose an odd prime \(\ell\mid b\). Bang–Zsigmondy gives distinct primitive odd primes of orders \(\ell,2\ell\) dividing \(r^b-1\). These lie outside r−1, which has an odd prime because \(r\equiv3\bmod4\) and \(r>3\). This would give at least three odd primes in the Y left support, contradiction. Therefore b=2. Now
\[
 3^cC^d=2^v r^a-1\equiv3\bmod5,\qquad
 r^2-1=2^u3^eC^f.
\]
We have \(u=1+\nu_2(r+1)\), and a,v even. In particular whenever \(r\equiv\pm1\bmod C\), we have \(2^v\equiv1\bmod C\), hence v cannot equal 2. In each such case v≥4 and the X product is 7 modulo8.

### 6.1. r=1 modulo 3 and r+1 has an odd factor

Because \(\nu_2(r-1)=1\) and 3 divides r−1, the odd support split is
\[
 r-1=2\cdot3^e,\qquad r+1=2^{u-1}C^f .
\]
Thus v≥4 by the preliminary observation.

* If \(r\equiv3\bmod5\), then \(3^e=(r-1)/2\equiv1\bmod5\), so 4 divides e. We get \(r+1=2(3^e+1)\), \(u=3\), and \(C^f=(3^e+1)/2\equiv1\bmod4\). Since e even, the Y odd part is 1 modulo4, contradiction.
* If \(r\equiv2\bmod5\), then \(3^e\equiv3\bmod5\), so e odd. As \(3^e+1\equiv4\bmod8\), u=4 and \(C^f=(3^e+1)/4\). If e=1 this is one, impossible. Otherwise f must be odd: even f would make the signed geometric quotient \(((-3)^e-1)/(-3-1)=(3^e+1)/4\) square, excluded by [Ljunggren's signed-base theorem (1943, pp.17–18)](https://msleziak.com/temp/Ljunggren.pdf) for base −3 and odd e>1. Now \(C^f\equiv1\bmod5\) implies \(C\equiv1\bmod5\). The X product residue modulo5 forces c odd, and its residue 7 modulo8 forces d odd and C=5 modulo8. With e,f odd and u even, both left squareclasses are 3C. The right halves are \(r^2\) and \(2^v r^a\), so the coprime normalized coordinates \(1,\ 2^{v/2}r^{(a-2)/2}\) in the minus Pell equation yield the PR 220 contradiction.

### 6.2. r=-1 modulo 3

Here 3 is in r+1 and r−1 necessarily has an odd prime, namely C. Thus
\[
 r-1=2C^f,\qquad r+1=2^{u-1}3^e.
\]
Again v≥4, since \(r\equiv1\bmod C\).

**r=2 modulo 5.** We have \(C^f=(r-1)/2\equiv3\bmod5\), so f odd and C is a nonresidue. The other relation \(2^{u-1}3^e\equiv3\bmod5\) implies \(u+e\) even. The X product has nonresidue character, so c+d odd.

If \(C\equiv1\bmod4\), the X left product 3 modulo4 requires c odd, hence d even; this gives 3 modulo8, impossible. If \(C\equiv3\bmod4\), the Y odd product 3 modulo4 and f odd imply e even, hence u even. The X product 7 modulo8 with c+d odd forces c even, d odd and \(C\equiv7\bmod8\) (the c odd/d even alternative gives 3 modulo8). The two left halves have shared squareclass C, and the same mixed-parity Pell contradiction applies.

**r=3 modulo 5.** We have \(C^f=(r-1)/2\equiv1\bmod5\) and \(2^{u-1}3^e\equiv4\bmod5\), hence \(u+e\) odd. If f even, \(r=2C^f+1\equiv3\bmod8\), so u=3, and the Y odd part 3 modulo4 requires e odd. Then u+e is even, contradiction.
If f odd, \(C\equiv1\bmod5\), so c odd from the X product modulo5. Its residue 7 modulo8 forces d odd and C=5 modulo8. Thus \(C\equiv1\bmod4\) and e odd, and \(r=2C^f+1\equiv3\bmod8\) gives u=3. Again u+e even, impossible.

### 6.3. r+1 is a pure power of 2

Then \(r=2^h-1\) is a Mersenne prime with h an odd prime (r≠3). Because r is 2 or 3 modulo5, necessarily \(h\equiv3\bmod4\) and r=2 modulo5. Set \(j=(h-1)/2\), positive odd. Now \(u=h+1\) is even and
\[
 3^e C^f=(r-1)/2=2^{h-1}-1=(2^j-1)(2^j+1).
\]
The case j=1 has only one odd prime, impossible. Otherwise the two coprime factors exceed one. Since j odd the plus factor contains 3, giving
\[
 2^j+1=3^e,\quad 2^j-1=C^f.
\]
If e odd then the odd geometric quotient forces e=1, j=1, already excluded. If e even then \(3^{e/2}\pm1\) are powers of 2 differing by 2, hence 2 and 4. This yields e=2, j=3, h=7, r=127, C=7, f=1, u=8.

At C=7, \(r\equiv1\bmod7\) implies \(2^v\equiv1\bmod7\) so v≥4. The X product \(3^c7^d\equiv7\bmod8\) gives c even,d odd; e even,f odd,u even in Y. Thus the left halves have common squareclass 7, while the right halves are \(r^2,\ 2^v r^a\) with even a,v. The normalized integer coordinates \(1,\ 2^{v/2}r^{(a-2)/2}\) are again mixed parity and coprime. PR 220 excludes them.

**Final right-singleton reduction.** All \(r\equiv3\bmod4\) are excluded for every odd m. Combining Sections 1–5 with PR 209, the only possible right-singleton parameters in the rank-six odd-m branch are therefore
\[
 \boxed{r\equiv1\bmod4,\qquad b=1.}
\]
This is independent of the number and multiplicities of external gap primes. PR 217 excludes the zero-external case and PR 220 excludes the sole external prime 5 case, but other b=1 external-prime patterns remain open.

## 7. Complementary left-singleton reduction: a=1 is necessary

The same fixed external prime 5 also closes the entire higher-exponent branch with the singleton at the left endpoint. Use [PR 207](../left_single_external_prime/README.md) with the audit repair and parity theorem of [PR 220](../right_single_b1_one_five_pell_closure/README.md):
\[
 X=2r^a,\quad Y=2^{u+1}r^b,\quad
 r^a+1=2^v3^c C^d,\quad 2^u r^b+1=3^e C^f.
\]
We have \(r\equiv7\bmod8\), \(r\equiv-1\bmod3\), \(r\ne3\), a,b odd, u even, v odd, u,v≥2. The odd right parts are 1 modulo4. Also 5 is external and the starts avoiding zero modulo5 are 1 or 2, so
\[
 2^u r^b\equiv r^a\bmod5,\quad r^a\bmod5\in\{1,3\},\quad r\bmod5\in\{1,2,3\}.
\]
As PR 207 establishes, a is either 1 or an odd prime. Suppose a>1.

### 7.1. a>3

The only new primitive odd prime in \(r^a+1\) is C. In this case 3 has no overlap with the geometric quotient, giving
\[
 r+1=2^v3^c,\qquad
 C^d=\frac{r^a+1}{r+1}.
\]
The signed-base Ljunggren theorem for \(-r\) excludes a square quotient for \(r\ge7,a>3\), hence d odd. Since \(r\equiv-1\bmod4\), the alternating geometric quotient is a modulo4, so \(C\equiv a\bmod4\).

* \(r\equiv2\bmod5\). Necessarily a=3 modulo4, \(r^a\equiv3\bmod5\), and \(C^d\equiv4/3=3\bmod5\); thus C a nonresidue and \(C\equiv3\bmod4\). The odd right part \(3^c C^d\equiv1\bmod4\) forces c+d even. But \(r^a+1\equiv4\bmod5\) a residue and \(2^v\) a nonresidue (v odd) force c+d odd. Contradiction.
* \(r\equiv3\bmod5\). Necessarily a=1 modulo4 and \(r^a\equiv3\bmod5\), giving \(C^d\equiv4/4=1\bmod5\), so C=1 modulo5 and 1 modulo4. The X right odd part requires c even. Yet \(r^a+1\equiv4\bmod5\) is a residue while \(2^v3^cC^d\) has nonresidue character. Contradiction.
* \(r\equiv1\bmod5\). The quotient gives \(C^d\equiv1\bmod5\), hence C=1 modulo5. From \(r^a+1\equiv2\bmod5\) and v odd, c even. The X odd right part 1 modulo4 and d odd give C=1 modulo4. Therefore the Y odd right part 1 modulo4 gives e even. But \(2^u r^b+1\equiv r^a+1\equiv2\bmod5\), a nonresidue, whereas \(3^e C^f\) is a residue. Contradiction.

### 7.2. a=3

Now LTE gives the identities
\[
 r+1=2^v3^{c-1},\qquad r^2-r+1=3 C^d.
\]
The allowed \(r^3\bmod5\in\{1,3\}\) restricts r to 1 or 2 modulo5.

If d is even, write \(z=C^{d/2}\) and \(t=(2r-1)/3\), integral since \(r\equiv-1\bmod3\). Then \((2z)^2-3t^2=1\); write \(2z=T_{2k+1},t=U_{2k+1}\) in the positive Pell sequence of Section 4. Besides the previous trace identity,
\[
 U_{2k+1}+1=2T_k U_{k+1},\qquad
 r+1=3T_k U_{k+1}.
\]
The first follows from \(T_k^2-3U_k^2=1\) and \(U_{k+1}=T_k+2U_k\); the second follows from \(3t=2r-1\).
Since \(r+1\) is supported on only 2 and 3, \(T_k\) is also. As in Section 4, for k≥2 we have \(T_k\ge7\), \(3\nmid T_k\), \(4\nmid T_k\), contradiction. For k=0 we get r=2, already excluded; for k=1, \(T_1=2,U_2=4\), so \(r+1=24,r=23\equiv3\bmod5\), not allowed. Hence d odd.

Since \(r^2-r+1\equiv3\bmod4\), \(C\equiv1\bmod4\), so c even. If \(r\equiv2\bmod5\), then \(C^d\equiv1\bmod5\), which is a residue, and \(r^3+1\equiv4\bmod5\), also a residue. But \(2^v\) is a nonresidue and \(3^c\) a residue, contradicting the X identity.
If \(r\equiv1\bmod5\), then \(C^d\equiv2\bmod5\), a nonresidue, and \(r^3+1\equiv2\bmod5\). The product \(2^v3^c C^d\) has two nonresidue factors and is a residue, again impossible.

Consequently **a=1 is necessary in every rank-six odd-m left-singleton configuration**, with no restrictions on the external prime factors.

## 8. Combined structural reduction

In the exact-six-prime support, odd-m counterexample pattern, where X is 6 modulo8 and Y is 0 modulo8 (no size-order assumption), we now force the singleton endpoint with 2-adic valuation one to have **its odd prime to the first power**. More explicitly:
* left singleton: \(X=2r\), \(r\equiv7\bmod8\), \(Y=2^{u+1}r^b\) with b odd;
* right singleton: \(Y+2=2r\), \(r\equiv1\bmod4\), \(X+2=2^{v+1}r^a\).

These are unbounded reductions for arbitrary odd multipliers. Both remaining exponent parameters (b in the left case and a in the right case) can still vary, as can the support primes and external factors. In particular this is not a solution of rank six or of #850.

## 9. Left singleton with exactly one external prime is now impossible

After Section 7, \(a=1\). In fact **\(r\equiv1\bmod5\)** for any odd-m left singleton.

Indeed the allowed \(r^a\bmod5\in\{1,3\}\) now permits only r=1 or 3 modulo5. Suppose \(r\equiv3\bmod5\). The two right halves then satisfy
\[
 2^v3^c C^d=r+1\equiv4\bmod5,\qquad
 3^e C^f=2^u r^b+1\equiv4\bmod5 .
\]
Since v odd, \(3^c C^d\) is a quadratic nonresidue modulo5, whereas \(3^e C^f\) is a residue. Both of these odd parts are 1 modulo4. The latter is not a square by PR 207 Section 3 (whose nonsquare claim is valid also when u=2, with the audit repair in PR 220).

* If \(C\equiv1\bmod4\), then c,e even. The first character condition forces C to be a nonresidue and d odd; the second then forces f even. Thus the Y odd part is square, contradiction.
* If \(C\equiv3\bmod4\), then c+d and e+f are even. The first character condition excludes c,d both even, so both odd, and since 3 is a nonresidue it forces C to be a residue modulo5. The second character condition then forces e even, hence f even. Again the Y odd part is square.

Therefore \(r\equiv1\bmod5\) as claimed. By quadratic reciprocity \((5/r)=(r/5)=1\).

PR 207 and PR 220 give that 5 is external. If b>1, we have b>a=1, so [PR 206 Section 3](../odd_multiplier_left_single/README.md) requires an external prime of odd valuation which is a quadratic **nonresidue** modulo r. One such prime is necessarily different from 5, which is a residue. If b=1, then a=b, for which PR 220 Section 6 already excluded the unique-external-prime case. Thus:

**Theorem.** Every rank-six odd-m left-singleton match has at least two distinct external primes in m. In the unequal-exponent branch b>1, one external prime is 5, and another is a quadratic nonresidue modulo r with odd valuation in m. No restriction on the magnitudes or multiplicities of external primes was used.

## Scope

All odd \(b>1\) are excluded for \(r\equiv1\bmod4\), even with arbitrarily many external gap primes. PR 209 already excluded even b≥4 in this prime-residue branch. Section 5 additionally excludes b=2 for both residues modulo 3 when r=1 mod4; Section 6 excludes r=3 mod4 entirely. Section 7 also eliminates a>1 in the left-singleton branch. Remaining cases include right b=1 with external primes not closed earlier, the left a=1 branch with at least two external primes, even m and larger supports.

The proof inherits the prior exact-six-support structural reduction, PR 209, classical Bang–Zsigmondy and Ljunggren, and the PR 220 Pell descent. The new modular implications are checked by finite Lean residue tables; the power-commutation contradiction and Pell trace identity are checked algebraically. This is not a kernel formalization of every inherited classical theorem or the overall problem. Independent human review and novelty assessment remain pending.
