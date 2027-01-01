# Radical-gap partitions: two complete exclusions and one restricted partition

Follow-up to [PR 197](../squarefree_center/README.md). Work in its even, exactly-six-prime, squarefree-gap, left-single-odd-prime branch with \(r\ne3\). All the following arguments are unbounded in the parameters.

Use the notation
\[
 a=\ell=2n+1\ge5\ \text{prime},\quad u=2h,\quad
 R=r^n,\quad U=2^h>R,
\]
\[
 Q=\frac{r^{2n+1}+1}{r+1}=C^d,\qquad
 X+1=s t^j,\quad Y+1=s^{2k}t .
\]
Here \(r\equiv11\bmod12\), \(r\ge11\), \(s\equiv7\bmod8\), \(t\equiv1\bmod8\), and \(C\equiv3\bmod4\). Since \(U^2-R^2=3Cst\equiv7\bmod8\), necessarily \(C\equiv3\bmod8\). The two positive coprime odd factors
\[
 L=U-R,\qquad H=U+R
\]
are both greater than one and \(LH=3Cst\), so there are seven unordered nonempty partitions of these distinct primes. Also \(h\ge7\), since \(U>r^n\ge121\). Thus \(H\equiv R\), \(L\equiv-R\bmod8\).

We use throughout the elementary bounds \(R^2(1-1/r)<Q<R^2\), following directly from the quotient definition.

## 1. Complete residue table

| Partition | residues (unordered) |
| --- | --- |
| \(3\mid Cst\) | \(3,5\) |
| \(C\mid 3st\) | \(3,5\) |
| \(s\mid3Ct\) | \(7,1\) |
| \(t\mid3Cs\) | \(1,7\) |
| \(3C\mid st\) | \(1,7\) |
| \(3s\mid Ct\) | \(5,3\) |
| \(3t\mid Cs\) | \(3,5\) |

Since \(r\equiv3\bmod4\), \(R\bmod8\) is 1, 3, or 7, never 5. For \(R\equiv1,7\), only the third, fourth, and fifth rows survive. For \(R\equiv3\), only the first, second, sixth, and seventh rows survive. In particular a singleton 3 must equal \(H\), but \(H>2R\ge242\). This eliminates the first partition.

## 2. Eliminate the singleton \(C\)

If \(C\) is a singleton, it must be \(H\), and \(R\equiv3\bmod8\); then \(n\) is odd, hence \(n\ge3\). In particular \(C>2R\), so \(C^d=Q<R^2\) forces \(d=1\). Consequently
\[
 C=Q,\quad L=C-2R=3st,\quad X+1=2(r+1)C-1 .
\]
Since \(st\mid X+1\), we have \(L\mid3(X+1)\), and reducing \(C\equiv2R\bmod L\) gives
\[
 L\mid 12(r+1)R-3 .
\]
But \(Q>(1-1/r)R^2\) and \(r\ge11,n\ge3\) imply
\[
 L>R[(r-1)r^{n-1}-2]>12(r+1)R-3>0.
\]
Indeed \((r-1)r^{n-1}\ge10r^2>12(r+1)+2\). Contradiction. The second partition is eliminated unconditionally in the stated branch.

## 3. Restrict the same-position partition \(3C\mid st\)

Write \(E=3C,\ D=st\). The residue table requires \(R\equiv1\) or 7, and \(D\mid 2rR^2+1\).

### Case E=H (that is, \(R\equiv1\bmod8\))

Then \(n\) is even and \(\ell\equiv1\bmod4\). Since \(r+1\equiv0\bmod4\), the alternating quotient \(Q\equiv\ell\bmod4\); as \(C\equiv3\bmod4\), \(d\) is even. Also \(3C=H>2R\), so \(C>2R/3\), and \(C^d=Q<R^2\) excludes \(d\ge4\). Thus \(d=2\).

Modulo 8 the quotient \(Q\) is \(2-\ell\) if \(r\equiv3\), and \(\ell\) if \(r\equiv7\). The equality \(Q=C^2\equiv1\bmod8\) therefore forces \(\ell\equiv1\bmod8\), giving \(n\ge4\).

Modulo \(D=3C-2R\) we have \(9C^2\equiv4R^2\). From \(rR^2+1=(r+1)C^2\) we obtain \((5r-4)R^2+9\equiv0\). Combining this with \(2rR^2+1\equiv0\) yields the small nonzero resultant
\[
 D\mid 13r+4.
\]
But \(C^2>(1-1/r)R^2\) gives \(C>(1-1/r)R\), hence
\[
 D=3C-2R>(1-3/r)R\ge(r-3)r^3>13r+4 .
\]
Contradiction.

### Case E=L (that is, \(R\equiv7\bmod8\))

Now \(r\equiv7\bmod8\), \(n\) is odd, \(r\ge23\), and \(d\) is odd. Also \(D=3C+2R>2R\).

* If \(d=1\), then \(C=Q\), and reducing \(3(X+1)=2(r+1)(3C)-3\) modulo \(D\) gives \(D\mid 4(r+1)R+3\). But \(D>3Q>4(r+1)R+3\) by the same height bound as Section 2. Contradiction.
* Let \(d=2m+1\), \(m\ge1\). Since \(3C\equiv-2R\pmod D\), the central congruence gives \(9r C^2\equiv-2\pmod D\). Also \(2(r+1)C^d=2rR^2+2\equiv1\pmod D\). Multiplying by \((9r)^m\) and substituting yields
\[
 D\mid F=(9r)^m-2(r+1)C(-2)^m. \tag{2}
\]
This integer is nonzero: its first term is coprime to \(C\), whereas its second is divisible by \(C\).
* If \(d=3\), then \(Q\equiv\ell\bmod8\) and \(C^3\equiv3\bmod8\), so \(\ell\equiv3\bmod8\). As \(\ell\ne3\), \(\ell\ge11\), \(n\ge5\). For \(r\ge23\), \(R^{1/3}\ge r^{5/3}>8r\), since \(r^2>512\). Since \(C^3<R^2\), we have \(4(r+1)C< R\) and \(9r<R\). Therefore \(0<F=9r+4(r+1)C<2R<D\), contradiction.
* If \(d\ge5\) and \(C\ge9r\), then \((9r)^m\le C^m<R\) by \(C^{2m+1}<R^2\). Also \(C^{m-1}\ge 2^{m+1}(r+1)\): for \(m=2\), \(C\ge9r\ge8(r+1)\), and induction multiplies the left side by \(C\ge2\) and the right by 2. It follows that \(2(r+1)C2^m\le C^m<R\), so \(|F|<2R<D\), contradicting (2).

Thus the same-position partition can survive only in the orientation \(3C=L,\ st=H\), with \(d\ge5\) odd and \(C<9r\). In this subcase \(c=1\) by PR 197, so \(r=3\cdot2^v-1\); also \(C\equiv1\bmod 2\ell\), giving \(\ell<(9r-1)/2\). Equation (2) is a new resultant to attack this remaining case.

## 4. Independent classical cross-check: signed Nagell–Ljunggren

We checked the **original** W. Ljunggren, *Noen setninger om ubestemte likninger av formen (x^n−1)/(x−1)=y^q*, Norsk Matematisk Tidsskrift **25** (1943), pp. 17–20 ([scan](https://msleziak.com/temp/Ljunggren.pdf#page=1)). Theorem 1 on p. 17 explicitly has \(|x|>1\), not merely \(x>1\); the negative-base case is separately treated on p. 18. Hence for \(r>1\) our quotient
\[
 Q=\frac{(-r)^\ell-1}{-r-1}=C^d
\]
cannot be a square. Thus \(d\) is odd throughout this branch, so \(\ell\equiv3\bmod4\) and \(n\) odd. This independently excludes **all** \(R\equiv1\bmod8\) rows, not just the same-position case in Section 3: \(R\equiv r\equiv3\) or \(7\bmod8\). The algebraic argument in Section 3 is retained to avoid making its partition exclusion depend on the classical theorem.

Moreover Ljunggren's Theorem 3, pp. 18–19, treats integer \(|x|>1\) and cube exponent when \(n\not\equiv-1\bmod6\), with exceptions only at \(n=3\). Consequently \(3\mid d\) forces \(\ell\equiv5\bmod6\) in our branch \(\ell\ge5\). No reliance on a recent retracted paper is needed. The Lean implication for even \(d\) uses the explicit no-square hypothesis; Ljunggren's proof itself is not kernel-checked.

For the surviving singleton and same-position partitions \(R\equiv7\), hence \(r\equiv7\bmod8\) and \(\ell\equiv3\bmod8\). The two mixed partitions have \(R\equiv3\), hence \(r\equiv3\bmod8\), \(\ell\equiv7\bmod8\). These are now the only residue families, contingent on the classical input.

## 5. Restrict singleton s to one exponent pair

Apply the signed square exclusion in Section 4, so a singleton \(s\) must equal \(H\), and \(r\equiv7\bmod8\), \(\ell\equiv3\bmod8\), \(n\equiv1\bmod4\). Since \(\ell\ne3\), \(n\ge5\), and \(r\ge23\).

Put \(E=3Ct=L\), so
\[
 s=2R+E,\quad U=R+E,\quad s^{2k}t=2rU^2+1.
\]
We have \(s>2R,\ U<s\). If \(k\ge2\), the left side is at least \(s^4>2rs^2+1\), impossible. Thus \(k=1\), and \(t<2r\) by the displayed center equation and \(U<s\).

If \(d=1\), then \(C=Q>(1-1/r)R^2\), hence \(s>3C>4rR\). From \(U=s-R\) it follows that
\[
 0<2r-t=\frac{4rRs-2rR^2-1}{s^2}<\frac{4rR}{s}<1,
\]
contradicting integrality. Thus \(d\ge3\) odd.

For \(d\ge5\), \(C^d=Q<R^2\) gives \(C<R^{2/5}\). With \(t<2r\) this implies
\[
 E/R<6r/R^{3/5}\le 6/r^2 < 1/(2r)
\]
because \(n\ge5,\ r\ge23\). If \(d=3\) and \(n\ge9\), similarly \(C<R^{2/3}\) and \(E/R<6r/R^{1/3}\le6/r^2<1/(2r)\). In either case,
\[
 0<2t-r=\frac{4rRE+3rE^2+2}{(2R+E)^2}
 < r(E/R)+\frac{3r}{4}(E/R)^2+\frac{1}{2R^2}<1.
\]
For the last inequality the three terms are respectively less than \(1/2,1/4,1/4\). This contradicts integrality. Therefore the only surviving singleton-\(s\) exponent pair is
\[
 \boxed{\ell=11,\qquad d=3,\qquad k=1,\quad t<2r}.
\]
It also has \(r=3\cdot2^v-1\) because \(d>1\) and the earlier right-endpoint multiplicity result forces \(c=1\). This is an exact, unbounded one-parameter-type residual family, not an exclusion of the entire singleton-\(s\) partition.

## Remaining partitions

Of the seven unordered partitions, two are completely excluded (singleton 3 and singleton C). The same-position partition is narrowed to the explicit one-sided subcase above. Four other partitions remain, including singleton \(s\) now restricted to \(\ell=11,d=3,k=1\); singleton \(t\), and the two mixed pairings \(3s\mid Ct\), \(3t\mid Cs\). The latter two require \(r\equiv3\bmod8\), \(n\) odd; then \(d\) is odd and \(\ell\equiv7\bmod8\), because \(C^d\equiv2-\ell\equiv3\bmod8\). None of these conclusions is a full solution of Erdős 850.

The Lean file formalizes the finite residue pattern, the small resultant \(13r+4\), and selected arithmetic inequalities. The number-theoretic reductions from the previous PRs are written proofs; they are not all formalized in Lean.
