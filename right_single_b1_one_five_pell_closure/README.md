# Right singleton b=1: close the unique external 5 case by parity descent

Continuation of [PR 219](../right_single_one_external_five_gcd/README.md). Work under the preceding rank-six odd-m right-singleton reduction, b=1, and assume 5 is the **unique distinct external prime** of the gap. No bounds on primes, exponents, m, or the height of the triples are assumed.

## 1. An elementary Pell-type descent

**Lemma (minus form).** Let \(R,C,B\) be positive integers satisfying \(R-CB^2=1\). There is no solution in integers \(x>0,y\) with x even to
\[
 R x^2-C y^2=1.
\]
We give a descent, not an appeal to a classification of Pell sequences.

Assume a solution with the smallest positive even x. Replace y by its absolute value; \(x\ge2,\ y>0\). Put \(A=2R-1\) and define
\[
 x'=Ax-2CB y,\qquad y'=Ay-2RB x.
\]
Since
\[
 A^2-4RCB^2=1,
\]
direct expansion gives \(Rx'^2-Cy'^2=1\). Also \(x'\equiv x\bmod2\). We claim \(0<x'<x\).
First,
\[
 (Ax)^2-(2CB y)^2
 =x^2+4CB^2>0,
\]
using both norm identities. Both terms being compared are positive, so \(Ax>2CB y\), hence \(x'>0\).
Next,
\[
 C(y^2-B^2x^2)=x^2-1>0,
\]
so \(y>Bx\). It follows that
\[
 x'<Ax-2CB^2x=(2R-1-2(R-1))x=x.
\]
This is a smaller positive even solution, contradiction.

This proof works for arbitrary positive R,C, not necessarily primes or nonsquares. In particular it applies whenever a right endpoint is multiplied by an even integer square and the two corresponding left halves have the same squarefree part.

**Companion lemma (plus form).** Let \(R,C,B\) be positive integers, \(C>1,\ CB^2-R=1\). Then \(Cy^2-Rx^2=1\) likewise has no solution with positive even x. Use \(A=2R+1\) and the same transformation \(x'=Ax-2CB y,\ y'=Ay-2RB x\). It preserves the norm and parity. Here
\[
 (CB y)^2-(Rx)^2=Rx^2+R+1>0,\quad
 C(B^2x^2-y^2)=x^2-1>0,
\]
so \(Rx<CB y\) and \(y<Bx\). Thus \(-x<x'<x\). If \(x'=0\), then \(Cy'^2=1\), impossible since C>1. Replace \(x'\) by \(|x'|\), a strictly smaller positive even coordinate, contradiction. This companion form is useful when the left endpoint is multiplied by an even integer square and the right halves have shared squarefree part greater than one.

## 2. Application to the surviving external-5 branch

PR 219 shows that in this right-singleton b=1 pattern we must have
\[
 \begin{gathered}
 v=2w,\quad a=2\eta+1,\quad \gcd(w,\eta)=1,\quad w,\eta\text{ odd},\\
 r\equiv2\bmod5,\quad Z=2^w r^\eta,\quad
 Z-1=5^{2k_0}C^\alpha s^{2h_0},\quad Z+1=3^{2c_0}t^\delta,
 \end{gathered}
\]
where the left primes are 3,C with \(C\equiv7\bmod8\), the center primes \(s\equiv7,t\equiv1\bmod8\), and \(\alpha,\delta\) odd. In particular the 3-adic valuation of the odd gap unit \(Z^2-1\) is even and its C-adic valuation is odd.

Write
\[
 X/2=r Z^2-1=3^c C^d,\qquad
 Y/2=r-1=2^u3^eC^f.
\]
From \(X/2\equiv7\bmod8\), C≡7 modulo8, the X exponents have c even, d odd. Since the Y odd part is 3 modulo4, \(e+f\) is odd.

Suppose e odd, hence f even. The unequal valuations c (even) and e (odd) give \(\nu_3(X-Y)=\min(c,e)\). This is even because the gap unit has even 3-valuation. Therefore \(c<e\). Similarly d (odd), f (even) differ, and their minimum is odd from the gap's C-valuation. Hence \(d<f\). Both left exponents decrease, making
\[
 X/2=3^c C^d<3^e C^f<r-1,
\]
contrary to \(X/2=rZ^2-1>r-1\).
Consequently **e is even and f is odd**.

The gap is divisible by 5 but no supporting prime equals 5. Thus \(X/2\equiv Y/2=r-1\equiv1\bmod5\), since \(r\equiv2\bmod5\). As c even and d odd, the first identity says C is a nonzero quadratic residue modulo5. Since e even, f odd, the second then implies \(2^u\) is a quadratic residue modulo5. Therefore **u is even**. (The finite character argument can be checked directly from the residues 1 and 4.)

We now have integer positive \(U,B\) with
\[
 U=3^{c/2}C^{(d-1)/2},\qquad B=2^{u/2}3^{e/2}C^{(f-1)/2},
\]
so the two left equations become
\[
 rZ^2-CU^2=1,\qquad r-CB^2=1.
\]
But \(Z=2^w r^\eta\) is positive even. This is precisely the forbidden configuration of the minus-form descent lemma. Contradiction.

**Theorem.** Under the rank-six support and odd-m right-singleton reduction, \(b=1\) cannot occur if the unique external gap prime is 5, regardless of its multiplicity. Together with PR 217 it now excludes the entire b=1 branch with no external prime or with 5 as the sole external prime. PR 219's hypotheses and reductions are inherited; other unique external primes, b>1, the unequal-exponent left singleton and larger support remain open.

## 3. Audit repair for an earlier left-singleton statement

Independent of the preceding closure, PR 207 section 3 used the residue-1 modulo8 of \(2^u r^b+1\) after excluding a square. That residue requires \(u\ge3\), whereas the standing assumptions also allow u=2. This missing case can be repaired directly.

Indeed 5 could only be the second right prime C (the earlier center and left-prime restrictions exclude it elsewhere). If C=5, PR 207 section 2 proves a=1, so \(5\mid r+1\), hence \(r\equiv-1\bmod5\). With b odd and \(5\mid2^u r^b+1\), this gives \(2^u\equiv1\bmod5\), hence \(4\mid u\). In particular u≠2. Thus either u=2, in which case C cannot be 5, or u≥4, when PR 207's residue-1 argument applies. The conclusion that 5 is external in the left-singleton branch is restored for all allowed u. The independent no-external argument in PR 207 section 4 was not affected by the omitted residue case.

## 4. Generalized descent: coprime coordinates of opposite parity

The companion descent has a stronger form that removes the need to know a solution with coordinate 1 in advance.

Let positive integers \(R,C\), \(C>1\), and two positive integer x-coordinates \(x_1,x_2\) occur in
\[
 Cy^2-Rx^2=1.
\]
If \(\gcd(x_1,x_2)=1\) and one coordinate is even, **this is impossible**. To see it, select a solution \((x_0,y_0)\) with least positive x and \(y_0>0\). For any solution \((x,y)\) with \(x>x_0,y>0\), set \(A=2R x_0^2+1\) and
\[
 x'=A x-2C x_0y_0y,\quad y'=A y-2R x_0y_0x.
\]
The norm identity \(A^2-4RC(x_0y_0)^2=1\) preserves the equation. Moreover
\[
 \begin{aligned}
 (C x_0y_0y)^2-(R x_0^2 x)^2&=R x_0^4+R x_0^2x^2+x_0^2>0,\\
 C((y_0x)^2-(x_0y)^2)&=x^2-x_0^2>0.
 \end{aligned}
\]
The first shows \(x'<x\), and the second \(x'>-x\) (use \(Cy_0^2=Rx_0^2+1\)). Also \(x'\ne0\) since C>1. Thus \(|x'|\) is positive and strictly smaller, and \(x'\equiv x\bmod x_0\). Induction on x proves that \(x_0\) divides every positive coordinate: if x>x0, apply the assertion to \(|x'|\); if x=x0 it is immediate. Coprimality of \(x_1,x_2\) now forces \(x_0=1\), and Section 1's plus-form descent excludes the even coordinate. This proof is kernel-checked in Lean as \`plus_coprime_mixed\`, including the minimal-coordinate argument.

The same technique in the minus form \(Rx^2-Cy^2=1,\ R>1\) uses \(A=2R x_0^2-1\). The transformed coordinate is positive and smaller for x>x0, by the identities
\[
 (Ax)^2-(2C x_0y_0y)^2=x^2+4C x_0^2y_0^2>0,\quad
 C((x_0y)^2-(y_0x)^2)=x^2-x_0^2>0.
\]
It is congruent to \(-x\bmod x_0\), so x0 divides all positive coordinates. Two coprime coordinates, one even, again force the minimal coordinate to be 1 and contradict Section 1. This is kernel-checked as `minus_coprime_mixed`.

These lemmas give a rank-independent obstruction: if the ratio of corresponding even endpoint halves is a rational square with reduced numerator even and denominator odd, then the opposite endpoint halves cannot have identical squareclass, provided the normalized R is greater than one for the minus-form obstruction, or the common opposite squareclass is greater than one for the plus-form obstruction. To obtain x1,x2, factor the common squarefree part R from the first two halves and divide their coordinate square roots by the gcd; absorb its square into R. The resulting coordinates are coprime and retain the parity difference. The two opposite halves supply the equations with constant ±1.

## 5. New unrestricted left-singleton parity theorem

Use the left pattern of [PR 207](../left_single_external_prime/README.md), for arbitrary odd m:
\[
 X=2r^a,\quad Y=2^{u+1}r^b,\quad
 r^a+1=2^v3^c C^d,\quad 2^u r^b+1=3^e C^f.
\]
Here r≠3, \(r\equiv3\bmod4,\ a,b\) odd, u even, \(u,v\ge2\), and the right support is \(\{3,C\}\). The original reciprocity restriction gives **both odd right parts 1 modulo 4** (at X the odd part of X+2, and at Y the odd part of Y+2, which is \(1\bmod4\) because u≥2).

Suppose v even. The X right half \(r^a+1\) is not square: otherwise the coprime odd factors of \(z^2-1=r^a\) would force one equal 1, giving z=2 and r=3, excluded. The Y right half is not square by PR 207 section 3 (the nonsquare claim there does not require the later \(u\ge3\) residue inference). Thus the two odd right parts \(3^c C^d\), \(3^e C^f\) are nonsquare and 1 modulo 4. If \(C\equiv1\bmod4\), the 3-exponents are both even and C-exponents both odd. If \(C\equiv3\bmod4\), each pair has equal parity and, by nonsquareness, both exponents odd. Hence the two right halves have **the same squarefree part \(D>1\)** (C or 3C).

Set \(R=r^{\min(a,b)}\); the two left halves are \(R x_1^2,R x_2^2\) with
\[
 x_1=r^{(a-\min(a,b))/2},\qquad
 x_2=2^{u/2}r^{(b-\min(a,b))/2}.
\]
These integers are coprime, x1 odd and x2 even. The two right halves therefore give \(D y_i^2-R x_i^2=1\). Section 4 excludes this. Consequently
\[
 \boxed{v\text{ is odd, and }r\equiv7\bmod8}
\]
in **every** left-singleton odd-m configuration, regardless of external prime content, size orientation or exponent ordering. The last congruence follows from \(\nu_2(r+1)=v\) (a odd).

## 6. Left singleton with a=b and exactly one external prime is impossible

By the repaired PR 207 result in section 3, the unique external prime is 5. If a=b, Y>X and
\[
 D=2r^a(2^u-1),\qquad L=2^u-1.
\]
The odd primes of L are exactly the four odd supporting primes \(3,C,s,t\) and 5, possibly with r also dividing L. Hence \(5\le\omega(L)\le6\), \(4\mid u\). The Bang–Zsigmondy budget gives \(\tau(u)\le8\); thus u is a power of 2 or \(4\ell,8\ell\) for an odd prime \(\ell\).

* A power of 2 gives only primes 3,5 or 1 modulo8; none is 7, contrary to the center of the residue-6 start.
* For \(u=8\ell,\ell\ne3\), seven distinct primitive primes are required, impossible. For u=24, L has six distinct primes \(3,5,7,13,17,241\), so r must be one of them but cannot be 3 or 5; none of the remaining possibilities is 7 modulo8 and −1 modulo3 (the only residue-7 candidate is 7 itself). For u=12, only four primes occur.
* For \(u=4\ell,\ell>3\), the primitive orders \(2,4,\ell,2\ell,4\ell\) give five distinct primes. Every prime other than 3,5 is 1 modulo \(\ell\); in particular s,t≡1 modulo \(\ell\). Thus \(X+1=2r^a+1\equiv1\bmod\ell\) forces \(r=\ell\). If r divided L it would be 1 modulo \(\ell\), contradiction. Therefore L has exactly the five distinct primes 3,5,C,s,t. The possibility \(\ell=5\) would give r=5, impossible. For \(\ell>5\), LTE at 3 and5 gives
\[
 2^\ell-1=A^\alpha,\quad 2^\ell+1=3B^\beta,\quad
 2^{2\ell}+1=5C_0^\gamma
\]
with distinct primes A,B,C₀. Modulo 8 the pure residual powers are respectively 7,3,5, so A≡7, B≡3, C₀≡5 (all three exponents odd). But both center primes must be 1 or 7 modulo 8, and only A of the three is eligible. Contradiction.

Thus the left branch with exactly one external prime has \(a\ne b\) and v odd, r≡7 modulo8. The unequal-exponent branch with external 5 remains open.

## Scope and formalization

The new Pell descent is elementary, with fully formalized reusable minus- and plus-form lemmas in Lean. The parity comparison and modular residue tables are checked separately; the application of PR 219 still inherits its written structural proof. Classical inputs in earlier PRs are not claimed to be fully formalized. #850 remains open for other configurations.
