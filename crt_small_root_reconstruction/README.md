# Reconstruction without assigning every prime to a position: a monic cubic lattice certificate

Continuation of [PR 265](../joint_spectral_witness/README.md). Write \(2\le M<N\) for the centers of a hypothetical match, \(D=N-M\), and \(F(X)=X^3-X\). The previous spectral relaxation survives; this note attacks the global size of the CRT residue directly. The result is a deterministic reconstruction and rejection procedure for a **specified partial prime-power chart**. It does not enumerate every possible chart and does not prove that no match exists.

## 1. One cubic absorbs the exponentially many position assignments

Suppose \(q_0,q_1\) are coprime positive moduli, \(q_0\mid F(M)\) and \(q_1\mid F(N)\), and let \(Q=q_0q_1\). These may be partial prime-power products. Neither modulus need be completely factored, nor do we need to know which of the three positions contains any particular prime. We need only the lower/upper center assignment of these two coprime moduli.

Choose \(\ell\equiv0\bmod q_0,\ \ell\equiv1\bmod q_1\) by ordinary CRT. Then the monic polynomial
\[
 P_D(X)=F(X)+\ell\big(F(X+D)-F(X)\big)
 =X^3+3\ell D X^2+(3\ell D^2-1)X+\ell(D^3-D)
\]
satisfies
\[
 \boxed{P_D(M)\equiv0\pmod Q.}
\]
It is cubic, not sextic: the leading terms of the two center polynomials cancel in their difference. An integer coefficient representative can be reduced modulo Q without changing the roots. This replaces a search over three positions for every prime by **one monic univariate small-root problem**. Any root must still be checked against the exact gap, all three support equalities and, when available, the rest of the chart.

We use the classical [Coppersmith univariate small-root theorem, Journal of Cryptology 10 (1997), 233–260](https://link.springer.com/content/pdf/10.1007/s001459900030.pdf) as context, but give an explicit finite-dimensional norm certificate for the cubic below. This is ordinary integer-polynomial lattice reduction; no multivariate small-root heuristic is needed.

## 2. Why a fixed dimension suffices for the actual maximal chart

For an actual match define \(Q_*=\operatorname{lcm}(F(M),F(N))\), allocating each prime's maximum power wholly to a side attaining that maximum (ties arbitrary). At odd primes, matching termwise support and uniqueness of position imply
\[
 v_p(\gcd(F(M),F(N)))\le v_p(D).
\]
At 2, the entire 2-part of \(F(M)\) is at most \(2(M+1)\), even if the high even endpoint switches sides. Therefore
\[
 G_*=\gcd(F(M),F(N))\le2(M+1)D
\]
and
\[
 Q_*=\frac{F(M)F(N)}{G_*}
 \ge \frac{N(N^2-1)M(M-1)}{2D}
 >\frac{(N^2-1)M(M-1)}2>\frac{M^4}{4}.
\]
The final relaxed inequality uses \(N\ge M+1,\ M\ge2\). Thus the actual smaller center lies below \((4Q_*)^{1/4}\). More generally the same reconstruction works with **partial** coprime oriented moduli whenever the product Q exceeds the fourth-power threshold for the specified search bound. Knowing the exact maximal chart is not required by the algorithm.

The full \(Q_*\) chart is used to prove an unconditional size margin, not to suggest that knowing the entire factorization of \(F(M),F(N)\) would be a hard reconstruction problem. In particular with a fixed squarefree gap and a known exact product, monotonic inversion can already be easy. The useful application is to partial powers, for which the quotient and the remaining factors are unknown.

## 3. Exact 15-dimensional certificate; at most 14 candidates

Take an integer bound \(B\ge M\) with \(B^4\le4Q\). For \(j=0,\dots,4,\ k=0,1,2\), use the fifteen integer polynomials
\[
 Q^{5-j}X^kP_D(X)^j.
\]
Every such polynomial is zero modulo \(Q^5\) at any modular root. Form their coefficient rows with the coefficient of degree \(i\) scaled by \(B^i\). Monicity makes the matrix triangular by degree, with determinant \(Q^{45}B^{105}\). A standard LLL-reduced first vector in dimension 15 has Euclidean norm at most
\[
 2^{14/4}(Q^{45}B^{105})^{1/15}=2^{14/4}Q^3B^7.
\]
By Cauchy–Schwarz its coefficient-weighted L1 norm is at most
\[
 \sqrt{1920}\,Q^3 B^7.
\]
It is strictly below \(Q^5\) when \(1920 B^{14}<Q^4\). Indeed from \(B^4\le4Q\),
\[
 1920^2 B^{28}\le1920^2\cdot4^7 Q^7<Q^8
\]
as soon as \(Q>60,397,977,600\). This is an exact integer threshold, not an asymptotic estimate.

The LLL vector is a nonzero polynomial \(g\) of degree at most 14; at every root \(0\le z\le B,\ P_D(z)\equiv0\bmod Q\), its value is divisible by \(Q^5\) but has absolute value less than \(Q^5\). It must be zero over the integers. Thus a specified mixed-modulus chart above this modest modulus threshold gives **at most fourteen possible centers**, and they can be found by exact univariate root isolation. Below the threshold the search bound \(B^4\le4Q\) is itself small (less than 702), and direct exhaustive checking suffices.

This result includes the maximal chart of every actual match, with \(B=\lfloor(4Q_*)^{1/4}\rfloor\), but also applies to every sufficiently informative partial chart. The outer search over possible moduli and assignments is still a serious obstacle, so this is not a finite global enumeration.

## 4. No orientation information: one sextic and a genuine smaller-gap branch

If the prime powers are not even assigned to the upper or lower center, but their product Q is known to divide \(F(M)F(M+D)\), use the monic sextic
\[
 P_D^{\rm both}(X)=F(X)F(X+D).
\]
The univariate small-root theorem gives all roots with \(|M|<\tfrac12 Q^{1/6-\varepsilon}\) for fixed \(\varepsilon>0\). In fact \(Q_*\) always divides this product. If the high 2-adic endpoint does not switch sides (also if the centers are even), then \(G_*\le2D\), hence \(Q_*>N^2M^3/8\). The unassigned sextic covers \(M\le N^{2/3-\eta}\) for fixed \(\eta>0\) at sufficiently large sizes. Without that 2-adic restriction the previous lower estimate gives \(Q_*>N^2M^2/8\), sufficient for \(M\le N^{1/2-\eta}\). These are asymptotic sufficient conditions for the algorithm, not existence exclusions.

There is also a gap-only useful branch: assume \(D=R\) is squarefree and that at every prime in \(R\) at least one of the two matched exponents is at least two. Then \(D^3\mid F(M)F(N)\) independently of the position and orientation assignments. Therefore in the range \(M\le D^{1/2-\eta}\), we can test a specified gap D by a single univariate sextic small-root reconstruction, with **no prime-power factorization or assignment**. If the unchanged primes' squarefree product \(U\mid D\) is known, the same statement applies with modulus \(D^3/U\) and its corresponding sixth-root bound. Merely knowing a squarefree gap does not imply the exponent-three divisibility if unchanged primes exist. This is a partial branch algorithm, not a proof that those gaps cannot exist.

## 5. Executable verification with partial moduli

The check.py program constructs integer lattice bases and verifies the returned combination \(T A=B_{\rm reduced}\) exactly; it checks that the first short-enough vector has weighted L1 norm strictly below \(Q^m\) before drawing any conclusion. It reconstructs the integer polynomial from the scaled coefficients, checks the explicit integer linear combination, factors it over the rationals with exact reconstruction, and independently isolates its real roots to locate all possible integer roots in the designated interval. Each reported candidate passes the original modular equation. If no certified short vector is found, the program must not report an exclusion.

Three synthetic tests use partial proper divisors of the two cubic products, not a supplied exact product. They recover the designated smaller integer from moduli of 156, 154, 178 bits, respectively. The two oriented tests use the monic cubic; the second test, with smaller/larger bit lengths 11 and 69, uses the orientation-free sextic. These are arithmetic instances of the reconstruction problem, deliberately not asserted to be matching triples. No new interval of #850 is declared excluded.

The implementation supplies exact rational floor to the SymPy 1.14 LLL routine, avoiding its pure-Python large-rational rounding issue, and afterwards verifies the integer lattice combination. Reproduction: python3 crt_small_root_reconstruction/check.py with SymPy 1.14.0. CRT.lean checks the polynomial identities, modular implications, numerical fourth-power margin and fixed-dimension cutoff, and the final inference that a sufficiently small multiple must be zero. The external LLL norm theorem and the polynomial factoring/isolating software are separately identified; neither is claimed to be entirely formalized here.

## 6. Next bottleneck

The previous relaxation allowed changes at large powers but could not control the actual unique CRT representative. We now have a fixed-size, certified route for checking any partial orientation chart, without enumerating its position assignments, and an orientation-free route in the separated-height branch. The remaining major task is to deduce a tractably enumerable collection of sufficiently large partial moduli directly from the forced high-power products, or prove that their monic cubic/sextic certificates cannot contain a positive integer matching root by exploiting coefficient structure. Merely recovering roots from known moduli does not solve the unknown-prime problem.


## 7. A bridge from the forced spectral rises to partial moduli

The conditional PR 264 estimates give \(\log R>.84\log N\) and \(I_2>.90\log N\) at \(\log N\ge100000\). For every prime occurrence with \(e_i-f_i\ge3\), retain the power \(p^{e_i-f_i}\) and put
\[
 W=R\prod_{i,p:\ e_i-f_i\ge3}p^{e_i-f_i}.
\]
An odd prime can rise in just its one position; 2 can rise at at most one position since one of the larger center's endpoints has valuation one. At a rising prime the exponent of \(W\) is \(1+e_i-f_i\le e_i\); at any other prime it is one. Hence \(W\mid F(N)\) and \(\log W\ge\log R+I_2>1.74\log N\).

Unlike the full least common multiple, this uses **only high-rise information from the larger block** plus its radical. No lower-side powers or position assignments need be supplied. For specified \(D,W\) the center \(M\) is a root of the monic cubic \(F(X+D)\bmod W\). If the height ratio obeys \(M\le N^{.55}\), then \(\log M/\log W<.55/1.74<1/3-1/100\), so the small-root theorem applies with a fixed positive margin. If \(M\le N^{.43}\), then \(M^4<W\), and the fixed 15-dimensional certificate applies directly. This proves a useful conditional partial-information recovery threshold; the high-rise primes and powers must still be found, with no claim that they can yet be generated exhaustively. For a known exact radical gap, \(R=D\) is already given.

[CI 53320463899](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53320463899) passed the three exact lattice recovery tests and all eight named Lean arithmetic lemmas with standard axioms only (no sorryAx or trustCompiler). The fixed LLL norm argument is mathematical, with the classical external LLL bound cited; the examples use the certificate's actual norm, not a heuristic success assumption.
