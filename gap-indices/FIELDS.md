# A fixed large prime power forces all six pair fields to vary

Use the notation of [the main note](README.md). Here a fixed large prime power means a power of a **fixed base** with the lower bound given below. Suppose one fixed prime $p$ satisfies at least one of
$$
p^{\nu_p(n)}> M^{0.9},\quad p^{\nu_p(m)}> M^{0.9},\quad
p^{2(\nu_p(X_h)-\nu_p(Y_h))}>M^{0.9}\quad(h=i,j).
$$
Then the squarefree parts of all three pair products in **each** triple tend to infinity. In fact only matching, $Z\le M^{1/100}$ and this valuation hypothesis are needed. The square at $k$ and the counts of primes are unnecessary in this lemma.

## 1. Adding a square root at infinity

If the conclusion fails, pass to an unbounded sequence fixing the shifts, valuation role, one pair and its squarefree part $D$. Write $v=n$ or $m$ according to the triple containing that pair. For fixed offsets $s<t$ from $k$, put
$$
J^2=(v+s)(v+t)/D,\qquad
U=\frac{2v+s+t+2\sqrt D J}{t-s}.
$$
At a match $J$ is the positive integer root. Changing its sign gives $U^{-1}$. These two expressions will cancel in the real product of the Subspace Theorem.

As in [PR 117, FORMS](../gap-nine/FORMS.md), put
$$
\lambda=m-n,\qquad C=\frac ZW=\frac{(m+t_i)(m+t_j)}{\lambda^2},\qquad t_h=h-k .
$$
Here $W=d^2c_i c_j$ is a positive integer less than $Z$ by [PR 112, §2](../gap-signs/README.md). Use the 888 integer coordinates
$$
W^{36}C^e\lambda^a m^b J^j,\qquad
0\le e\le36,\quad a\ge0,\quad b,j\in\{0,1\},\quad a+b+j\le6.
$$
They have maximum size $O(M^{6.36})$. As formal functions, after division by $W^{36}$ these monomials are independent even over $\overline{\mathbb Q}$. Indeed $C,\lambda$ are algebraically independent, $m$ has degree two over their field by the discriminant $1+4C\lambda^2$, and the two distinct factors in $DJ^2$ make it nonsquare in $\overline{\mathbb Q}(n,m)$.

All rows below are given as polynomials in the unscaled monomials. They evaluate with the common factor $W^{36}$. Reduce $J^2$ by its equation and reduce
$$
m^2=C\lambda^2-(t_i+t_j)m-2.
$$

## 2. Forms at the real place

For each $0\le e\le33$ and $b=0,1$ take
$$
C^e U^a\lambda^b,\qquad -(6-b)\le a\le 6-b.
$$
For negative exponents use the explicit inverse above. The total degree in $\lambda,m,J$ is at most six. Reducing the powers of $m$ costs at most three additional powers of $C$, so these rows fit.

To check independence, work over $\overline{\mathbb Q}(C)$. The element $v$ is transcendental over this field. If $v=m$, the equation for $\lambda^2$ has two distinct simple zeros in $v$, and adjoining $\lambda$ has degree two. If $v=n$, the equation
$$
(C-1)\lambda^2-(2v+t_i+t_j)\lambda-(v+t_i)(v+t_j)=0
$$
has discriminant $1+4C(v+t_i)(v+t_j)$, nonsquare as a polynomial in $v$ over that field. In both cases adjoining $J$ to the field of $C,v,\lambda$ again has degree two. Moreover $v$ is rational in $U+U^{-1}$ and $J$ is a constant multiple of $U-U^{-1}$. Thus $U$ is transcendental over the coefficient field and $\lambda$ has degree two over the field of $C,U$. This proves independence of the 816 rows. Complete them by 72 original coordinate projections.

For each fixed $e,b$, the powers of $U$ cancel in the product. Exactly $34\cdot11$ rows have $b=1$. The log of the absolute product at infinity is therefore at most
$$
\left(888\cdot36/100+34\cdot11+72\cdot6\right)x+O(1)
=1125.68x+O(1).
$$

## 3. Forms at the one finite place

According to the valuation hypothesis choose
$$
P=n,\quad m,\quad\text{or}\quad
(1+C)m+t_{h'}+Ct_h-2C\lambda=CX_h^2/Y_h
$$
respectively, with $h'$ the other member of the pair $i,j$. For the last choice $\nu_p(\lambda)=\nu_p(Y_h)$ and $p\nmid Y_{h'}$. Thus in all cases $\nu_p(P)\log p>0.9x$.

Use the rows
$$
C^e P^a\lambda^b J^j,\quad b,j\in\{0,1\},\quad a+b+j\le6,\quad
0\le e\le36-a-\lfloor a/2\rfloor.
$$
They fit by the reductions above. The coefficient rows are identical to the ones in [PR 117 §2](../gap-nine/FORMS.md) with the column range extended to 36 and $J$ replacing the formal first power of the old square root. No square of $J$ occurs in this calculation. [check.py](check.py) certifies full row rank modulo 1009 in all eight choices of shifts and roles. For a direct proof one can also use [PR 115, FIXED §3](../gap-escape/FIXED.md), since $J$ has degree two over the same base field.

Complete the rows with original coordinate projections, which are integral at $p$. As $W^{36}C^e$ is integral, each of the selected rows has valuation at least $a\nu_p(P)$. The sum of $a$ is 1926, giving a negative log of the local product greater than $1733.4x$.

## 4. Conclusion

Use [the $p$-adic Subspace Theorem, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) with the two places $\infty,p$. At each place the rows form an invertible matrix with fixed algebraic coefficients. Their combined absolute product is at most $\exp(-607.72x+O(1))$, smaller than the inverse sup norm for large matches. Thus all such vectors lie in finitely many proper rational linear subspaces.

Each nontrivial relation gives a nonzero polynomial in $n,m$ by formal independence, taking the norm over $J$ and clearing denominators. [PR 98, §2](../power-gap/README.md) excludes infinitely many matches on any such fixed curve. This proves the claimed divergence, with no numerical cutoff.
