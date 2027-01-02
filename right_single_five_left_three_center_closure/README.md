# Complete the inverse mixed allocation: 5 left, 3 center

Follow-up to [PR 227](../right_single_one_external_unchanged_prime/README.md) and [PR 228](../right_single_three_left_five_center_closure/README.md) in the exact-six support, odd-m right-singleton pattern with a single external prime \(p\ne5\). PR 225 forced \(g=2\), and PR 227 reduced the 5-left/3-center pattern to an unchanged left prime C with surplus gap valuation. We eliminate that remaining pattern using only the two quadratic characters modulo C and 5.

Use the inherited notation
\[
 X/2=C^c5^d,\quad r-1=2^u C^e5^f,\quad X+1=3^i s^j,\quad Y+1=3^h s^k,
 \quad Z=2^w r^\eta,\quad D=2r(Z^2-1).
\]
Here \(r\equiv1\bmod5,\ r\equiv-1\bmod3,\ w\) even, \(\eta\) odd. PR 227 gives the following:
* \(C\equiv3\) or \(7\bmod8\), \(s\equiv7\bmod8\);
* \(c=e\) odd, \(\alpha=\nu_C(Z-1)>c\), u odd, d>f with d,f of opposite parity; d is odd if \(C\equiv3\bmod8\), even if \(C\equiv7\bmod8\);
* C and s lie in minus, 3 and the sole external prime p lie in plus; 5 may be either, depending on \(w\bmod4\);
* \(\nu_5(Z^2-1)=f\), and i,h even, j odd, k even, by the center residues 3 and 7 modulo8.

Since 5 grows, the exact difference at the left endpoint gives
\[
 C^c5^f(5^{d-f}-2^u)=X/2-Y/2=r(Z^2-1).
\]
Thus
\[
 \boxed{5^{d-f}-2^u
    =r C^{\alpha-c} s^\beta 3^\delta p^\ell},
 \tag{1}
\]
where \(\beta=\nu_s(Z-1),\delta=\nu_3(Z+1),\ell=\nu_p(m)>0\). This equality is valid for both locations of 5.

## 1. Determine the quadratic characters of C and s modulo 5

Since \(\alpha>c\), equation (1) gives \(5^{d-f}\equiv2^u\bmod C\). Both exponents d−f and u are odd and C is an odd prime distinct from 5, so
\[
 (5/C)=(2/C).
\]
Quadratic reciprocity at 5 gives \((C/5)=(5/C)\). Therefore C is a nonresidue modulo 5 if \(C=3\bmod8\), and a residue if \(C=7\bmod8\).

Also \(r=1\bmod5\) and \(Z=\pm1\bmod5\) imply \(X+1=2rZ^2-1\equiv1\bmod5\). As \(X+1=3^i s^j\) with i even and j odd, this implies **\((s/5)=1\)**.

## 2. 5 cannot be in plus

If \(5\mid Z+1\), then minus is \(Z-1=C^\alpha s^\beta\) and \(Z-1\equiv-2\bmod5\), a nonresidue.

But if \(C=7\bmod8\), both C and s are quadratic residues modulo 5 by Section 1. If \(C=3\bmod8\), the minus residue 7 modulo8 forces \(\alpha\) even, \(\beta\) odd (PR 227), so \(C^\alpha s^\beta\) is again a residue modulo 5. Both contradict \(Z-1=-2\bmod5\).

Thus 5 belongs to minus, \(4\mid w\), and the only possible allocation remaining from PR 227 is
\[
 C\equiv3\bmod8,\quad
 Z-1=C^\alpha5^f s^\beta,\quad
 Z+1=3^\delta p^\ell
\]
with \(f,\alpha\) even and \(\beta\) odd. In particular \((C/5)=-1,\ (s/5)=1\). Since the X center exponent at s is odd and Y even, \(\beta\) odd means s decreases. The other center prime 3 must grow; hence \(\delta=h\) even.

## 3. Contradiction at the residual equation modulo 5

Now \(Z+1\equiv2\bmod5\) is a nonresidue. Since \(\delta=h\) even and \(Z+1=3^\delta p^\ell\), it follows that
\[
 (p^\ell/5)=-1.
\]
Also \(\alpha-c>0\) is odd, because \(\alpha\) even and c odd. Evaluate both sides of (1). Its positive left side has residue \(-2^u\bmod5\), a nonresidue (u odd and −1 a residue modulo 5). But the right side is a residue: \(r=1\bmod5\), and its factors have characters respectively
\[
 (r/5)=1,\quad (C^{\alpha-c}/5)=-1,\quad
 (s^\beta/5)=1,\quad (3^\delta/5)=1,\quad (p^\ell/5)=-1 .
\]
Their product is +1. This is impossible.

**Theorem.** Under the rank-six odd-m right-singleton reduction b=1 with exactly one external prime other than 5, the entire allocation **5 left and 3 center is impossible**, with no bound on primes or exponents.

Together with PR 228, both mixed placements have been eliminated. The only possible one-external-prime configurations in this branch have \(g=2\) and **both 3 and 5 at the same position** (both left or both center). The p-free factor must still contain an unchanged supporting exponent with strictly larger gap valuation (PR 227). Neither same-position branch is claimed solved.

The modular character tables and exact quotient transfer are checked in Lean. Quadratic reciprocity and the previous rank-six reduction are written arguments.
