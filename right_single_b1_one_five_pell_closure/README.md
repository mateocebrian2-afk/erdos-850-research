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

**Theorem.** Under the rank-six support and odd-m right-singleton reduction, \(b=1\) cannot occur if the unique external gap prime is 5, regardless of its multiplicity. Together with PR 217 it now excludes the entire b=1 branch with no external prime or with 5 as the sole external prime. PR 219's hypotheses and reductions are inherited; other unique external primes, b>1, the left singleton and larger support remain open.

## 3. Audit repair for an earlier left-singleton statement

Independent of the preceding closure, PR 207 section 3 used the residue-1 modulo8 of \(2^u r^b+1\) after excluding a square. That residue requires \(u\ge3\), whereas the standing assumptions also allow u=2. This missing case can be repaired directly.

Indeed 5 could only be the second right prime C (the earlier center and left-prime restrictions exclude it elsewhere). If C=5, PR 207 section 2 proves a=1, so \(5\mid r+1\), hence \(r\equiv-1\bmod5\). With b odd and \(5\mid2^u r^b+1\), this gives \(2^u\equiv1\bmod5\), hence \(4\mid u\). In particular u≠2. Thus either u=2, in which case C cannot be 5, or u≥4, when PR 207's residue-1 argument applies. The conclusion that 5 is external in the left-singleton branch is restored for all allowed u. The independent no-external argument in PR 207 section 4 was not affected by the omitted residue case.

## Scope and formalization

The new Pell descent is elementary, with a fully formalized reusable minus-form lemma in Lean. The parity comparison and modular residue tables are checked separately; the application of PR 219 still inherits its written structural proof. Classical inputs in earlier PRs are not claimed to be fully formalized. #850 remains open for other configurations.
