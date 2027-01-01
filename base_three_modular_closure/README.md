# Base three: modular closure using 5, 7 and 13

This gives a short, unconditional arithmetic exclusion of the exceptional \(r=3\) branch of PRs [200](../base_three_radical_gap/README.md) and [202](../base_three_odd_crossed/README.md), **without** their Cohn, logarithmic, or Wieferich search inputs. We retain only established preceding structural reductions of the minimal-six-support, squarefree radical-gap, single-left-odd-prime pattern. Together with [PR 199](../singleton_center_elimination/README.md), it closes the whole left-single-prime pattern in that setting; it does not prove general rank six or Erdős problem 850.

Use
\[
 X=2\cdot3^a,\quad Y=3\cdot2^{u+1},\qquad
 3^a+1=4BC^d \ \text{in the odd-u reduced case},\quad
 3\cdot2^u+1=B^e C,
\]
with distinct odd support primes \(3,B,C,s,t\). As in PR 197, \(a>1\) (the \(a=1\) center is 7, a prime power), \(u\ge2\), and the other exponent of 3 is one because the gap is squarefree. Also \(a\equiv1\bmod4\), \(a\) is an odd prime or the square of an odd prime, and the four other primes are all \(1\bmod3\). All statements used below are exact.

## 1. Modulo 5 also eliminates even u directly

This is a simplification of the even-u argument in PR 200. If \(u\) is even then \(Y>X\) by the previously established orientation. Since \(a\equiv1\bmod4\), \(3^a\equiv3\bmod5\). No prime among \(B,C,s,t\) can be 5 (each is \(1\bmod3\)), so the center \(Y+1=6\cdot2^u+1\) is nonzero modulo 5. Thus \(u\not\equiv2\bmod4\), and \(u\equiv0\bmod4\). But
\[
 BCst=2^u-3^{a-1}\equiv1-1=0\bmod5,
\]
impossible. No Pell or linear-logarithm theorem is needed.

## 2. Odd u: modulo 5 forces u=1 modulo 4 and d even

For odd \(u\), the written reductions of PR 200 up through its crossed right and center shape give
\[
 X>Y,\quad a\equiv1\bmod8,\quad
 3^a+1=4BC^d,\quad 3\cdot2^u+1=B^e C,
\]
\[
 2\cdot3^a+1=s^{2k}t,\quad
 6\cdot2^u+1=st^j,\quad j\text{ odd},\quad
 BCst=3^{a-1}-2^u.
\]
Here \(d\ge2,e\ge1,k\ge1\). These shape reductions only use elementary size/valuation arguments and the signed Ljunggren no-square input where both right exponents could equal two (see below for an elementary alternative); they do not depend on the analytic bounds or the published Wieferich search. All four primes are nonzero modulo 5. Let \(P=3^a,\ U=2^u\) modulo the indicated modulus.

Modulo 5, \(P=3\). Since \(u\) is odd, \(U=2\) or 3. If \(U=3\), then \(B^eC=3U+1=0\), impossible. Therefore \(U=2,\ u\equiv1\bmod4\). Our equations reduce to
\[
 BC^d=1,\quad s^{2k}t=2,\quad st^j=3,\quad BCst=4\pmod5.
\]
The two center equations imply that \(t\) is a quadratic nonresidue and \(s\) is a quadratic residue (as \(j\) is odd; 2 and 3 are nonresidues). Thus \(st\) is a nonresidue. The gap equation implies \(BC\) is a nonresidue too. If \(d\) were odd, \(BC=(C^{1-d})\) would be a residue. Hence **d is even**. In particular every odd-d case is also excluded by this elementary route.

## 3. Modulo 7 fixes the remaining exponent classes

Since \(a\) is an odd prime or an odd prime square, \(a\equiv1\bmod8\), and \(a>1\), the only possibility with \(3\mid a\) is \(a=9\). It is excluded because
\[
 (3^9+1)/4=4921=7\cdot19\cdot37
\]
has three distinct prime factors, contrary to its support of two. Thus \(3\nmid a\). Modulo 7, \(P=3\) or 5 according as \(a\equiv1\) or \(5\bmod6\), and \(U\in\{1,2,4\}\).

If \(P=5\), \(X+2\equiv2(P+1)\ne0\) and \(X+1\equiv4\ne0\). Then \(U=1\) is impossible because \(Y+1=6U+1=0\); \(U=2\) is impossible because \(Y+2=2(3U+1)=0\). For \(U=4\), the gap quotient \(P/3-U=0\) modulo 7 even though none of \(B,C,s,t\) is divisible by 7 (the X right and center are nonzero). Contradiction. Thus \(P=3\). Then \(X+1=0\), so \(Y+1=0\) by equal center supports, requiring \(U=1\).

Consequently
\[
 a\equiv1\bmod24,\qquad u\equiv9\bmod12 .
\]

## 4. Modulo 13: the final contradiction

Since the order of 3 modulo 13 is 3 and the order of 2 is 12, the preceding congruences give \(P=3,\ U=5\). Therefore
\[
 BC^d=1,\quad B^e C=3,\quad
 s^{2k}t=7,\quad st^j=5,\quad BCst=P/3-U=9\pmod{13}.
\]
All four primes are nonzero modulo 13, as their center and right products are nonzero.

The nonzero square residues modulo 13 are \(\{1,3,4,9,10,12\}\). From even \(d\) and \(BC^d=1\), \(B\) is a square residue. Since 3 is a square residue, \(B^e C=3\) shows \(C\) is also a square residue. Hence \(BC\) is a square residue.

But 7 and 5 are nonresidues. The center equations imply \(t\) is a nonresidue and \(s\) is a residue, as \(j\) is odd. Hence \(st\) is a nonresidue. This makes \(BCst\) a nonresidue, whereas the gap equation requires 9, a residue. Contradiction.

Thus the odd-u branch is impossible as well.

## 5. Remove the signed Ljunggren input from the crossed-right shape

In PR 200, the possibility that both exponents of the right primes at \(X+2\) are at least two was excluded using that \(Q=(3^a+1)/4\) cannot be square. In the present setting there is a direct modular alternative.

Before that step, the established odd-u center shape \(s^{2k}t,st^j\) holds with \(j\) odd. If both right exponents at X are at least two, their valuations at Y are exactly one, so \(Q'=BC\). The previous elementary height comparison forces both X exponents to be exactly two or gives an immediate inequality contradiction. In the former case \(Q=(BC)^2\); modulo 5, \(Q\equiv1\), while \(Q'=BC\equiv2\) because \(u\equiv1\bmod4\) (the nonzero Y-right equation forces this). Thus \(Q\equiv4\pmod5\), absurd. This eliminates the square possibility with no signed Ljunggren theorem. The possibility that both right exponents at X are one is excluded by the size of \(BCst=(3^{a-1}-2^u)\), as in PR 200. Hence the crossed right shape used in Section 2 follows without that external theorem.

## Status and verification

The three-modulus proof was independently checked by exhaustive residue enumeration of the simultaneous original equations, with positive representatives of exponents modulo 12 and a representative of a modulo 24. Among 62,208 parameter combinations, 7,776 pass modulo 5, 1,008 pass also modulo 7, and **none** pass modulo 13. The short proof above explains the obstruction rather than depending on that enumeration.

Lean verifies the finite quadratic-residue implications and the modular exponent cycles. The preceding reductions to this support pattern are written proofs, not claimed as a fully formalized theorem of rank six. The previously investigated right-single-odd-prime pattern, odd starts, higher support size and nonsquarefree gaps remain open.
