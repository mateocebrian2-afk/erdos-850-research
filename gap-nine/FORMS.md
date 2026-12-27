# The linear forms in PR 115, with one fixed choice of dimensions

This answers [review 9knuwb](https://erdosproblemaday.com/submission/9knuwb) for the conclusion about the eight changes. Here the number of coordinates is always **792**. This specialization avoids taking a limit in the dimension. The general estimate in [FIXED.md](../gap-escape/FIXED.md) uses the same construction at varying fixed dimensions.

## 1. The theorem and the vector

Use [Evertse, Theorem 9.2, equation (9.2)](https://pub.math.leidenuniv.nl/~evertsejh/dio17-9.pdf#page=2). For $B$ independent linear forms at **each** place of $\{\infty\}\cup S$, with fixed algebraic coefficients, and fixed $\epsilon>0$, all nonzero integer vectors satisfying
$$
\prod_{v\in\{\infty\}\cup S}\prod_{\ell=1}^{B}|L_{v,\ell}(\mathbf z)|_v
\le \|\mathbf z\|_\infty^{-\epsilon}
$$
lie in finitely many proper rational linear subspaces. We use $|p|_p=p^{-1}$ and all our forms have rational coefficients.

For the nine-prime conclusion take $S=\{2,3,5\}$, or include any additional **fixed** primes. Assume two distinct members of $S$ are among the eight selected changes. Take these two places, their roles and $k$ fixed along a subsequence. Use coordinate projections at infinity and at every other place of $S$. We give the forms at the two chosen places below.

Keep the [main hypotheses](README.md) and put
$$
t_h=h-k,\quad \lambda=m-n,\quad C=Z/W=(m+t_i)(m+t_j)/\lambda^2,\quad H_0=\sqrt{nm},\quad B=792 .
$$
Index the coordinates in lexicographic order by
$$
0\le e\le32,\quad 0\le a\le6,\quad b,j\in\{0,1\},\quad a+b+j\le6.
$$
The vector has integer coordinates
$$
z_{eabj}=W^{32}C^e\lambda^a m^b H_0^j .
$$
Indeed $W$ and $H_0$ are positive integers. Since $W<Z\le M^{1/100}$, we have $\log\|\mathbf z\|_\infty\le 6.32x+O(1)$. The product at infinity has log at most
$$
\left(\sum_{e,a,b,j}(a+b+j)+792\cdot32/100\right)x+O(1)
=(2739+253.44)x+O(1).
$$

## 2. A selected fall in the pair, or either extreme at the endpoint

Use the following polynomial $P$ depending on the role of the prime.

| Role | $P$ |
|---|---|
| Fall at $k$ | $m-\lambda$ |
| Rise at $k$ | $m$ |
| Fall at $h=i,j$, other shift $h'$ | $(1+C)m+t_{h'}+Ct_h-2C\lambda$ |

The last polynomial is $C X_h^2/Y_h$. Since $\nu_p(\lambda)=w$ for a fall and $\nu_p(Y_{h'})=0$ there, its valuation is $2(r-w)$. In each row $\nu_p(P)\log p>0.9x$ by [PR 115, §2](../gap-escape/README.md).

For each index with $e+a+\lfloor a/2\rfloor\le32$, expand
$$
C^eP^a\lambda^bH_0^j
$$
using $m^2=C\lambda^2-(t_i+t_j)m-2$ until linear in $m$. Use its coefficient row in the original monomials $C^e\lambda^a m^bH_0^j$ as a linear form on $\mathbf z$. This fits the index ranges since the factor $P^a$ costs at most $a$ powers of $C$ and the reduction costs at most $\lfloor a/2\rfloor$ more. In index order append coordinate projections whenever they increase the rational rank, stopping at rank 792.

There are 706 original rows. [check.py](check.py) constructs them for all eight combinations of shifts and roles and certifies rank 706 in each case by reduction modulo 1009, hence also over the rationals. A field-theoretic proof is in [FIXED §3](../gap-escape/FIXED.md). Evaluation gives the displayed polynomial times $W^{32}$. Thus the local negative log of the product is at least
$$
0.9x\sum_{\text{706 rows}}a=0.9\cdot1682x=1513.8x.
$$

## 3. A retained rise

Fix $h$, $h'$ as above, and one sign $\tau=\pm1$. In formal variables $C,\lambda$, compute through $\lambda^{23}$ using
$$
\delta=t_{h'}-t_h,\quad V_0=0,\quad V_{i+1}=(C\lambda^2-V_i^2)/\delta,\quad
m=V_{24}-t_h,\qquad
H_0=\tau m\sum_{d=0}^{23}\binom{1/2}{d}(-\lambda/m)^d .
$$
Here $m$ is a unit of the formal series ring since $t_h\ne0$. Let $A_J$ have columns indexed as in §1. Its row $(d,f)$, $0\le d<J$, $0\le f\le32+\lfloor d/2\rfloor$, consists of
$$
[C^f\lambda^d]\ C^e\lambda^a m^bH_0^j
$$
in those columns. This lists all coefficients at these orders, since $V$ is a series in $C\lambda^2$. To specify the linear forms unambiguously, run $J=24,23,\ldots,0$. Take the standard rational nullspace basis of $A_J$ by reduced row echelon form, setting one free variable at a time to one in index order and other free variables to zero. Use these vectors as coefficient rows, keeping a row precisely when it increases the span of those kept. At $J=0$ this completes a basis. For every $J$ at least $\dim\ker A_J$ of the final rows belong to $\ker A_J$.

To check the gain, put $u=\min(r,w/2)$, so $u\log p>x/5$. At the point in question $\nu_p(\lambda)=r$, $\nu_p(C\lambda^2)=w$, and $V=Y_h$ is the unique root of positive valuation of $V(V+\delta)=C\lambda^2$. The recurrence converges formally to the expansion at that root. For large matches $\nu_p(m)\le1$ and $\nu_p(n)\le1$. Truncating the square-root expression gives the correct $H_0$ for one of the two signs up to valuation $24r-O_p(1)$, by squaring and using $\nu_p(2H_0)\le2$. This sign works at every lower truncation as well. Choose it on a subsequence. The forms then depend on no varying data.

In detail, expand first in $\lambda,T=C\lambda^2$ of weights one and two. The series for $V$ in $T$ has integral coefficients. Expand any negative power of $m$ in $V$ about $-t_h$ to the required fixed order, with bounded losses including at 2. For each column $W^{32}C^e$ is integral. Every omitted term of weight at least $J$ therefore has valuation at least $Ju-O_p(1)$, using finite truncations as in [FIXED §4](../gap-escape/FIXED.md). All terms of smaller weight cancel for a row in $\ker A_J$ after substituting $T=C\lambda^2$. This argument allows $\nu_p(C)<0$.

Counting rows in the defining matrices gives
$$
\sum_{J=1}^{24}\dim\ker A_J\ge
\sum_{J=1}^{24}\max\left(0,792-33J-\sum_{d=0}^{J-1}\lfloor d/2\rfloor\right)=8295.
$$
Consequently the negative log of the local product is at least $1659x-O_p(1)$.

## 4. End of the argument

At the two chosen places together we gain at least $3027.6x-O_S(1)$. Subtracting the cost at infinity leaves $35.16x-O_S(1)$, enough for $\epsilon=1$ in §1. There are only finitely many choices of the two primes, shifts, roles and signs. We can apply the theorem separately to each.

A proper rational subspace imposes a nonzero polynomial relation on $n,m$. Indeed $C,\lambda$ are algebraically independent as functions, $m$ has degree two over their field by the discriminant $1+4C\lambda^2$, and $nm$ is nonsquare in $\mathbb Q(n,m)$. Hence the 792 formal monomials are independent over $\mathbb Q$. Divide out $W^{32}$, take the norm for $H_0^2=nm$ and clear denominators to get the claimed nonzero polynomial. By [the fixed-curve argument, PR 98 §2](../power-gap/README.md), each such polynomial vanishes for only finitely many matches. This excludes two fixed changes along an unbounded sequence. There is no numerical bound here on the exceptional heights.
