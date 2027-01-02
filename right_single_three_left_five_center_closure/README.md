# Complete the 3-left, 5-center exclusion by Bennett–Walsh

Follow-up to [PR 227](../right_single_one_external_unchanged_prime/README.md), in the rank-six odd-m right-singleton branch, b=1 and exactly one external prime \(p\ne5\). That PR reduces the mixed placement with 3 left and 5 center to
\[
 r-1=2^u3^e C^f,\quad 2r-1=5^h s^k,\quad
 u,f,h,k\text{ even},\ e\text{ odd},\ s\equiv7\bmod8
\]
where C and s are distinct supporting primes, \(r\ge61\), and all center exponents are positive. We now rule out even the displayed exceptional pattern with unchanged 5 valuation, using a theorem about quartic Pell equations, not an exponent or height cutoff.

## 1. The Y-endpoint data yield a Pell equation with prescribed trace

Put
\[
 V=2^{u/2}3^{(e-1)/2}C^{f/2},\qquad W=5^{h/2}s^{k/2}.
\]
Thus \(r-1=3V^2\), \(2r-1=W^2\), so
\[
 W^2-6V^2=1,\quad 5\mid W,\quad V,W>0.
\]
The fundamental positive solution of \(T^2-6U^2=1\) is \((T,U)=(5,2)\) (U=1 gives 7, not a square). By the ordinary Pell-unit parametrization all positive solutions are
\[
 T_n+U_n\sqrt6=(5+2\sqrt6)^n,\qquad n\ge1 .
\]
Equivalently the first coordinates satisfy \(T_0=1,\ T_1=5,\ T_{n+2}=10T_{n+1}-T_n\).
In particular, modulo 5 and modulo 8 respectively, the recurrences give
\[
 T_{n+2}\equiv-T_n\bmod5,\quad
 T_{2j}\equiv1\bmod8,\quad T_{2j+1}\equiv5\bmod8 .
\]
These assertions can be obtained by two-step induction, with the displayed initial values. Because \(5\mid W=T_n\), n must be odd, so \(W\equiv5\bmod8\).

We also have \(W=5^{h/2}s^{k/2}\) with \(s\equiv7\bmod8\). The independent order-two residues 5 and 7 imply \(h/2\) odd and \(k/2\) even. Therefore
\[
 W=5A^2,\qquad A=5^{(h/2-1)/2}s^{k/4}\in\mathbb Z_{>0}.
\]
The integrality of A follows from the indicated parities (h≥2, k≥2). Thus the original Pell equation becomes
\[
 \boxed{25A^4-6V^2=1}.
\]

## 2. A proven quartic uniqueness result

M. A. Bennett and G. Walsh, [*The Diophantine equation \(b^2X^4-dY^2=1\)*, Proceedings AMS 127 (1999), 3481–3491, Theorem 1.2 on p. 3482](https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf#page=2), prove that for squarefree integers \(b,d>1\), the displayed quartic has at most one positive integer solution; the index of its Pell trace is the first divisibility index of b. Both b=5 and d=6 are squarefree and greater than 1. There is the explicit solution \((A,V)=(1,2)\), since \(25-6\cdot4=1\). Hence it is the only one, giving
\[
 W=5,\qquad 2r-1=25,\qquad r=13.
\]
This violates \(r\ge61\) (and the required center support of two distinct primes).

**Theorem.** Under the rank-six odd-m right-singleton reduction b=1 with exactly one external prime other than 5, **the entire mixed allocation 3 left and 5 center is impossible**, including the equal-5 gap valuation exception of PR 227. No numerical bound on r, m, p, a or v is used.

The elementary Pell trace parity, squareclass arithmetic and final finite contradiction have Lean checks. Bennett–Walsh Theorem 1.2 is a verified external classical input, not a theorem proved from first principles in this Lean file. The other mixed allocation (5 left, 3 center), the equal-position configurations, the left singleton with ≥2 external primes, even m and larger supports remain open. No global solution claim.
