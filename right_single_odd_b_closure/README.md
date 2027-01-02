# Right singleton: eliminate every odd b greater than one for r = 1 mod 4

Continuation of [PR 220](../right_single_b1_one_five_pell_closure/README.md).
Under the existing exact-six-support, odd-gap-multiplier reduction, take the right singleton pattern
\[
 X+2=2^{v+1}r^a,\quad Y+2=2r^b,\quad
 X/2=2^v r^a-1=3^c C^d,\quad
 Y/2=r^b-1=2^u3^e C^f.
\]
Assume the singleton prime \(r\equiv1\bmod4\) and \(b>1\) odd. The conclusion below is independent of the number and multiplicities of external gap primes.

**Theorem.** This entire branch is impossible. In conjunction with [PR 209](../right_single_external_five/README.md), for \(r\equiv1\bmod4\) the only remaining right-singleton exponents are \(b=1,2\).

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

## Scope

All odd \(b>1\) are excluded for \(r\equiv1\bmod4\), even with arbitrarily many external gap primes. PR 209 already excluded even b≥4 in this prime-residue branch. Remaining cases include b=2, b=1 with external primes not closed earlier, the right r=3 mod4 branch, the unequal-exponent left branch, even m and larger supports.

The proof inherits the prior exact-six-support structural reduction, PR 209, classical Bang–Zsigmondy and Ljunggren, and the PR 220 Pell descent. The new modular implications are checked by finite Lean residue tables; the power-commutation contradiction and Pell trace identity are checked algebraically. This is not a kernel formalization of every inherited classical theorem or the overall problem. Independent human review and novelty assessment remain pending.
