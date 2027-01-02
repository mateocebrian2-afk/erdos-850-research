# Entire a=1 chart: absolute weighted height ratio and non-effective finiteness by the p-adic Subspace Theorem

Continuation of [PR 260](../right_single_a1_padic_gap/README.md), but **the main argument does not require the small-gap restriction, the center order N, any bound on external primes, or even the center equations**. We use only the endpoint equations of the already-reduced a=1 chart:
\[
 3^cC^d+1=2^v r,\qquad r-1=2^u3^e C^f.
 \tag{1}
\]
Here r,C are distinct odd primes different from 3, C>10000; c,d,e,u positive, v≥4, d odd and f positive even (PR 243). In particular f≥2 and d≠f. Write
\[
 R=\log r,\quad H=\log(2^v r),\quad L=\log C,\quad Y=H/L.
\]
We prove an absolute bound on Y and then **non-effective finiteness of the entire a=1 endpoint chart**, for arbitrary c/e and d/f. This is a new theoretical finiteness result, not an effective cutoff for C itself or a proof that the finite exceptional set is empty.

## 1. Weighted logarithmic forms give an absolute height ratio

The earlier applications used unweighted exponent maxima. Both the real and the 2-adic forms admit weighted bounds in this setting; their interaction controls Y independently of C.

### 1.1. A weighted 2-adic bound

Use the primary source Y. Bugeaud and M. Laurent, [*Minoration effective de la distance p-adique entre puissances de nombres algébriques*, J. Number Theory 61 (1996), Theorem 3 and Corollary 1, manuscript p.4](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4), DOI [10.1006/jnth.1996.0152](https://doi.org/10.1006/jnth.1996.0152). The explicit estimate involves
\[
 B'=\frac{b_1}{D\log A_2}+\frac{b_2}{D\log A_1},\qquad
 \max\{\log B'+\log\log p+0.4,\ 10\log p/D,\ 10\}^2.
\]
Apply it to the difference of powers using \(\alpha_1=3,\alpha_2=-1/C,b_1=c,b_2=d,p=2\). The algebraic numbers are multiplicatively independent 2-adic units, local degree, ramification and residue degree all one; g in that theorem is one. Because d is odd the valuation of \(3^c-(-1/C)^d\) is exactly v by (1). Set \(\log A_1=\log3,\log A_2=L\); these meet the stated lower bounds. Then
\[
 B'=c/L+d/\log3=\frac{c\log3+d L}{L\log3}<Y
\]
since \(c\log3+dL<H\) and \(\log3>1\). The corollary's coefficient is \(48/(\log2)^4\), and \(\log3<2,\ \log2>1/2,\ \log2<1\). Hence, using a deliberately enlarged constant,
\[
 \boxed{v/L<1600(10+\log Y)^2.} \tag{2}
\]
Here Y>1, since r>C^f≥C². This avoids any dependence on the unweighted, possibly enormous, exponent c.

### 1.2. A weighted real bound

Use E. M. Matveev, [*An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Izv. Math. 64 (2000), Theorem 2.1, equation (1.3) and p.1219](https://doi.org/10.1070/im2000v064n06ABEH000314). The primary text indexing confirms the weighted parameter \(B=\max(1,\max_j |b_j|A_j/A_n)\), and the main theorem's explicit constants on p.1219. Do not substitute the unweighted version used in earlier notes.

By (1),
\[
 \Gamma=(c-e)\log3+(d-f)L-(u+v)\log2
 =\log\!\left(1+\frac{1-2^{-v}}{r-1}\right),
\]
so \(0<\Gamma<1/(r-1)\). Use bases \(2,3,C\) with weights \(\log2,\log3,L\), placing C last. Their real logarithms are linearly independent over the integers (unique factorization) and the last coefficient d−f is nonzero. The weighted parameter satisfies
\[
 B\le Y
\]
because \((u+v)\log2\le H\), \(|c-e|\log3\le H\), and \(|d-f|L\le H\), from (1). For n=3, field degree 1, and real embedding, the theorem's coefficient \(C(3,1)\) is bounded by
\[
 (16/6)\cdot27\cdot9\cdot5\cdot16^4\cdot(9/2)
 =955514880<10^9.
\]
Also \(C_0=20.2+5.5\log3<32\), product of weights \(<2L\), and \(W_0=\log(1.5e B)<2+\log Y\). Thus the generously enlarged bound \(\log|\Gamma|>-10^{12}L(2+\log Y)\) gives
\[
 \boxed{R/L<1+10^{12}(2+\log Y),} \tag{3}
\]
using \(\log(r-1)>R-\log2\).

### 1.3. Close the self-referential ratio

Since \(H=v\log2+R\), (2)–(3) give
\[
 Y<1600(10+\log Y)^2+1+10^{12}(2+\log Y).
\]
If \(Y=10^{14} z^2,\ z\ge1\), then \(\log Y<33.6+2(z-1)\), so \(2+\log Y<36z\) and \(10+\log Y<44z\). The right side is strictly below \(10^{14}z^2\), contradiction. Therefore
\[
 \boxed{Y<10^{14},\qquad d,f<10^{14},\qquad v/L<4\cdot10^6.} \tag{4}
\]
This is an absolute upper bound on the height **ratio** and the two C-exponents, not yet on H or C. Remarkably it requires no comparison of c and e. In particular either of the gaps c−e and e−c can be arbitrary.

## 2. Non-effective finiteness of the entire a=1 chart

This follows by an S-adic approximation argument using the fact that f≥2 and d−f≠0, both established in the previous chart reduction. This step works even if the difference c−e is large, by absorbing its power of 3 into the S-smooth part of the numerator or denominator.

Let \(D_*=|d-f|\ge1,\ \sigma=\operatorname{sgn}(d-f)\). Then
\[
 3^{c-e}C^{d-f}=2^{u+v}(1+\theta),\qquad
 \theta=\frac{1-2^{-v}}{r-1},\quad 0<\theta<\frac1{r-1}.
\]
Divide the two signed exponents by \(D_*\), taking remainders in \([0,D_*-1]\):
\[
 \sigma(u+v)=D_*x+i,\qquad -\sigma(c-e)=D_*y+j,\qquad
 \alpha=(2^i3^j)^{1/D_*}.
\]
The quotients x,y may have either sign. Then
\[
 C=\alpha 2^x3^y(1+\theta)^{\sigma/D_*}.
\]
By (4), \(D_*<10^{14}\), and i,j have at most \(D_*\) possibilities each. Hence **α ranges over a finite set of positive real algebraic numbers**, each satisfying \(1\le\alpha<6\). Our argument includes the case α=1; do not assume irrationality.

Write \(C/(2^x3^y)=A/B\) in lowest terms, explicitly
\[
 A=C\,2^{\max(-x,0)}3^{\max(-y,0)},\quad
 B=2^{\max(x,0)}3^{\max(y,0)}.
\]
These integers are coprime since C≠2,3, and \(A>0,B>0\). They satisfy
\[
 \frac AB=\alpha(1+\theta)^{\sigma/D_*},\qquad
 0<\left|\frac AB-\alpha\right|<\frac6{r-1},\qquad
 \frac BA<2.
 \tag{5}
\]
The error bound holds because for an integer \(D_*\ge1\) and θ>0, the positive \(D_*\)-th root of \(1+\theta\) differs from 1 by at most θ, and its reciprocal has at most the same error. Nonzero error follows from θ>0. The reciprocal ratio bound follows since r>2, \(1+\theta<2\), and \(\alpha\ge1\).

Let \(M=\max(A,B)\). Since \(|x|\le(u+v)/D_*+1,\ |y|\le |c-e|/D_*+1\),
\[
 \log M\le\log C+|x|\log2+|y|\log3
 <2\log C+2H<3\cdot10^{14}\log C.
\]
In particular
\[
 C\le M<C^{3\cdot10^{14}}. \tag{6}
\]
The S-adic contribution of the 2 and 3 factors is exactly
\[
 |AB|_2|AB|_3=\frac C{AB}.
\]
For the places \(\{\infty,2,3\}\), take the two linear forms \(A-\alpha B,B\) at infinity and the coordinate forms \(A,B\) at each finite prime. They are independent at each place, including when α is rational. The corresponding product of absolute values is
\[
 \begin{aligned}
 |A-\alpha B|\,|B|\prod_{p=2,3}|AB|_p
 &=\frac BA\,C\,|A/B-\alpha|\\
 &<\frac{12 C}{r-1}\le\frac{12}{C},
 \end{aligned}
\]
where the last inequality uses \(r-1=2^u3^eC^f\ge C^2\). By (6), this product is \(<12 M^{-1/(3\cdot10^{14})}\), and hence for all sufficiently large M it is
\[
 \boxed{<M^{-1/(6\cdot10^{14})}.} \tag{7}
\]

Apply the two-dimensional p-adic Subspace Theorem (H. P. Schlickewei, [*On linear forms with algebraic coefficients and diophantine equations*, J. Number Theory 9 (1977), DOI 10.1016/0022-314X(77)90073-7](https://doi.org/10.1016/0022-314X(77)90073-7)), in the standard formulation of the product of independent forms over a finite set of places; see also the exact statement in Y. Bilu, [*The many faces of the subspace theorem*, Séminaire Bourbaki 967, §2.2](http://www.numdam.org/item?id=AST_2008__317__1_0). The hypotheses are fixed algebraic coefficients, the fixed set of places, nonzero primitive integer vectors, fixed positive exponent, and the bound (7) for sufficiently large M. For each fixed α, the theorem puts all these integer vectors in finitely many proper rational linear subspaces of \(\mathbb Q^2\). Each such line contains at most one primitive positive integer vector, so the possible fractions are finite. The finitely many small-height vectors do not affect the conclusion. Taking the finite union over α proves that A/B ranges over a finite set.

Crucially, C is the unique prime factor of A outside \(\{2,3\}\). It is therefore determined by that primitive fraction, and takes only finitely many values. Bound (4) then gives finitely many H, in the sense that their real values have a finite common upper bound; all positive integer endpoint exponents and primes occurring in (1) are bounded. The center exponents and primes, if present, are bounded by the associated finite endpoints.

We have thus proved the following **unconditional, non-effective finiteness statement**, using the cited classical theorems:

\[
 \boxed{\text{The complete reduced }a=1\text{ chart admits only finitely many solutions.}}
 \tag{8}
\]

This argument does not supply an explicit computable maximum for C or an enumeration of these solutions. It does not assert that there are none. It leaves the global rank-six closure and Erdős #850 open. The non-effectivity is in the Subspace Theorem step, not in the weighted preliminary bound (4).

## 3. Additional absolute order-cofactor bound (in the previous potentially unbounded regime)

Although unnecessary for (8), (4) also improves the former polynomial restrictions. When the standing center assumptions and C∤vEΔ hold, E=v. From PR 257, \(J=|\Delta|/N<36H/R\), and since R>2L and \(v/L<4\cdot10^6\), we have \(H/R<1+2\cdot10^6\), hence \(J<10^8\).

The exact triple-generator packing of PR 259 gives \((mL)^3<81 vJST\). Since \(ST<gE=gv\), we obtain
\[
 m^3 v/g<81J(v/L)^3<6\cdot10^{29}. \tag{9}
\]
Thus the cofactor v/g is absolutely bounded, not just polynomial in b0. In c≠e, the old inequality \(gN\le3^{b_0}\le3v\) also gives \(m^3N<1.8\cdot10^{30}\). These restrictions are effective and may aid a future effective proof or finite check, but are not needed to invoke the Subspace Theorem.

## 4. Verification and limitations

The Lean file checks the coefficient-weight inequalities, explicit numerical self-cutoff, the absolute cofactor transfer, primitive fractions on a rational line, elementary root-error bounds and the two-dimensional S-adic product inequality. The published Bugeaud–Laurent, Matveev and Schlickewei theorems are cited inputs, not re-proved in Lean. In particular the entire finiteness conclusion (8) is a written mathematical proof with these standard inputs, not claimed to be a complete kernel formalization. Human peer review remains pending. Earlier bounded branches still need exclusion, and the a>1 unbounded-d/f regime, other remaining odd/even branches and higher support ranks remain to be resolved.

### Reproducible verification

[Lean CI 53312930784](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53312930784) passed all 12 named arithmetic theorems with only the standard axioms (no `sorryAx` or `trustCompiler`). The Subspace Theorem and both logarithmic estimates are explicit external inputs, and the final instantiation and mathematical proof are in the written argument above.
