# A fixed set of primes can contain at most one of the eight changes

Use $M,N,i,j,k,X_h,Y_h,g_h,n,m,Z,W$ as in [the main note](README.md). In §§1–4 assume only matching and a square ratio at $k$. We do **not** assume eight changes. Write $[d]_S$ for the part of a positive integer $d$ supported on a fixed finite set $S$ of rational primes.

## 1. Statement

As $M\to\infty$ through matches, put $x=\log M$ and $z=(\log Z)/x$. For $h=i,j$ set $r_h=\nu_p(X_h)$, $w_h=\nu_p(Y_h)$. Define
$$
E_p=\max\left(\nu_p(n),\nu_p(m),\
\max_{h=i,j}2(r_h-w_h)_+,\
\max_{\substack{h=i,j\\w_h>r_h}}2\min(2r_h,w_h)\right)
$$
with an empty maximum zero. For each fixed integer $l\ge2$,
$$
\boxed{(1-1/l)\sum_{p\in S}E_p\log p
\ \le\ x+2l\log Z+o(x).} \tag{1}
$$
In particular at $Z\le M^{1/100}$, taking $l=8$ gives $\sum E_p\log p\le(232/175+o(1))x$. A further consequence is
$$
\boxed{[nm X_i^2X_j^2Y_iY_j]_S\le M^{7/5}}
\quad\text{for all sufficiently large matches with }Z\le M^{1/100}. \tag{2}
$$
When $\log Z=o(x)$, the exponent in (2) can be replaced by $1+o(1)$. Compared with [the earlier fixed-set bound](../multiplicity-gap/README.md), the square root of $nm$ lets us include the upper factors $Y_iY_j$ as well.

## 2. A space of functions

Let $\lambda=m-n$, $C=Z/W=(m+t_i)(m+t_j)/\lambda^2$, $t_h=h-k$, $H=\sqrt{nm}\in\mathbb Z$. Use a positive integer $D$ and $L=lD$. Consider the functions
$$
 C^e \lambda^a m^b H^j,\qquad
 0\le e\le L,\quad b,j\in\{0,1\},\quad a\ge0,\quad a+b+j\le D. \tag{3}
$$
There are $B=4D(L+1)$ of them. They are linearly independent over $\mathbb Q$ as functions of two independent indeterminates $n,m$ with $H^2=nm$. Indeed $C,\lambda$ are algebraically independent, $m$ has degree two over their field by the discriminant $1+4C\lambda^2$, and $nm$ is nonsquare in $\mathbb Q(n,m)$.

Evaluate (3) and multiply the vector by $W^L$ to obtain integer coordinates. The log of its sup norm is $O_{D,l}(x)$ since $1\le W< Z\le (M+1)^2$. At infinity the **mean** log absolute value over its $B$ coordinates is at most
$$
\frac D2 x+L\log Z+O(x)+O_{D,l}(1) . \tag{4}
$$
Indeed $W^{L-e}Z^e\le Z^L$, and the average total degree $a+b+j$ is $D/2+O(1)$ with an absolute constant.

We use the [p-adic Subspace Theorem, Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) and the [fixed-curve argument in PR 98, §2](../power-gap/README.md). For fixed $D,l$, at each $p\in S$ we may replace the coordinates by any invertible rational change of basis from a **fixed finite list**. The sum over infinity and $S$ of the mean log absolute values is at least $-o(x)$, in the sense that it eventually exceeds $-\epsilon x$ for every $\epsilon>0$. Use $|p|_p=p^{-1}$. Indeed dividing by a common gcd can only decrease the product over these places. Violations place primitive vectors in a finite union of proper rational linear subspaces. Any resulting relation on (3) gives a nonzero polynomial in $n,m$ by taking the norm over $H$ and clearing denominators. The fixed-curve argument excludes infinitely many matches on any such curve. This is the ineffective step. We take the height limit with the spaces fixed, before allowing $D$ to grow.

## 3. Large powers in $n,m$ and falls at the pair

At each $p$ choose a term attaining $E_p$. When it is among the first three types, use the corresponding linear polynomial $P$ from
$$
n,\qquad m,\qquad
P_h=C X_h^2/Y_h=(1+C)Y_h+(t_{h'}-t_h)-2C\lambda
$$
where $h'$ is the other shift. At a fall $r_h>w_h$, $\nu_p(\lambda)=w_h$ and $\nu_p(P_h)=2(r_h-w_h)+\nu_p(Y_{h'})\ge 2(r_h-w_h)$. Thus $\nu_p(P)\ge E_p$.

The following functions belong to the space in (3) and are independent:
$$
 C^e P^a \lambda^b H^j,\quad b,j\in\{0,1\},\quad
 a+b+j\le D,\qquad 0\le e\le L-a-\lfloor a/2\rfloor .
$$
Here and below the exponents are nonnegative integers. For membership expand $P^a$ and reduce $m^2=C\lambda^2-(t_i+t_j)m-2$. Each reduction using a new power of $C$ removes at least two powers of $m$, so the stated budget suffices.

For independence take $y=Y_h/\lambda$, $\delta=t_{h'}-t_h=\pm1$. Then
$$
\lambda=\frac{\delta y}{C-y^2},\qquad
Y_h=\frac{\delta y^2}{C-y^2},\qquad
P_h=\frac{\delta C(y-1)^2}{C-y^2}.
$$
Each of $P_h,m=Y_h-t_h,n=m-\lambda$ is a rational function of degree two in $y$ over $\mathbb Q(C)$ without cancellation. Each together with $\lambda$ recovers $m$, hence $y$. Thus $\lambda$ has degree two over $\mathbb Q(C,P)$, and $H$ gives a further degree two.

Complete this independent family to a basis using original coordinates. After the common scaling, every selected function has valuation at least $a E_p$, since $W^L C^e$ is integral. Averaging the exponents $a$ over the whole basis gives at least
$$
\frac{4\sum_{a=0}^{D-2}a(L+1-3a/2)}{4D(L+1)}
=\frac D2(1-1/l)+O_l(1). \tag{5}
$$
This bounds the mean valuation from below after multiplication by $E_p$.

## 4. A rise and its two square-root branches

Suppose a rise at $h$ attains the maximum. Write $r=r_h$, $w=w_h$, $\delta=t_{h'}-t_h$, $V=Y_h$, $u=\min(r,w/2)$, so $E_p=4u$. Now
$$
\nu_p(\lambda)=r,\qquad V(V+\delta)=C\lambda^2,\qquad
m=V-t_h,\qquad H^2=m(m-\lambda).
$$
We can assume $u$ exceeds a constant depending on $D,l,p$, because otherwise the identity basis gives valuation at least zero at a bounded loss. In particular $\nu_p(m)\le1$.

Treat $C$ as a formal parameter. At $\lambda=0$ use the branch $V=0$ and the two choices
$$
V=\frac{C\lambda^2-V^2}{\delta},\qquad H=\pm m(1-\lambda/m)^{1/2}.
$$
The coefficient of $\lambda^d$ in any element of (3) is a polynomial in $C$ of degree at most $L+\lfloor d/2\rfloor$. Indeed $V$ is a series over $\mathbb Z$ in $C\lambda^2$ with zero constant term, and $m$ has nonzero constant term $-t_h$. Expansion of $H$ and products preserves the bound.

For an integer $J\ge1$ let the subspace consist of forms whose expansion vanishes up to and excluding degree $J$, **identically** in $C$. Its codimension is at most
$$
J(L+1)+\sum_{d=0}^{J-1}\lfloor d/2\rfloor
\le J(L+1)+J(J-1)/4 . \tag{6}
$$
These are fixed rational spaces for each sign. Choose a basis adapted to the nested subspaces through $J=4D$. This gives only finitely many basis choices.

Here is the local justification of the valuation gain, including $p=2$. In the actual evaluation $T=C\lambda^2$ has valuation $w$, since $V+\delta$ is a unit. The solution $V$ of positive valuation is unique by subtracting two solutions. Truncating its integral series in $T$ at degree $J-1$ makes an error of valuation at least $Jw$. For $H$ use the polynomial through degree $J-1$ in the expansion of $m(1-\lambda/m)^{1/2}$. Its square differs from $H^2$ by a quantity of valuation at least $Jr-O_{J,p}(1)$ because $\nu_p(m)\le1$. One sign therefore approximates $H$ to that precision up to a bounded loss, by factoring the difference of squares and using $\nu_p(2H)\le2$. The sign can be fixed for all $J\le4D$ by using the highest truncation first. Negative powers of $m$ in the expansion can in turn be truncated in $V$ about $-t_h$, with only bounded losses for fixed truncation.

Equivalently we may truncate in the two variables $\lambda,T$, with weights 1 and 2. Each omitted monomial of weight at least $J$ has valuation at least $Ju$ up to fixed coefficient costs. The initial factor $W^L C^e$ is integral. After $T=C\lambda^2$ the lower weight terms vanish by the formal conditions in (6). Thus each form in the $J$-th subspace, on the scaled vector, has valuation at least $Ju-O_{D,l,p}(1)$.

Summing the dimensions in (6) divided by $B$ gives a mean vanishing order at least
$$
\sum_{J=1}^{4D}\left(1-\frac{J(L+1)+J(J-1)/4}{4D(L+1)}\right)
=2D(1-2/(3l))+O_l(1).
$$
Negative lower bounds near the end of the sum are harmless. Multiplying by $u=E_p/4$ gives at least the coefficient in (5) up to $O_l(E_p)+O_{D,l,p}(1)$.

Combine (4) and (5) with this rise bound and the Subspace Theorem. Divide by $Dx/2$ and take a limsup first for fixed $D,l$. The sum of $E_p\log p$ is $O_S(x)$. Letting $D\to\infty$ proves (1).

## 5. From local weights to primes

For the claimed product version, at $k$ the valuation $\nu_p(nm)$ costs $\max(\nu_p(n),\nu_p(m))+\nu_p(g)$. At $h=i,j$ a nonrise has $2r+w=2(r-w)+3w$, where $w=\nu_p(c_h)$. At a rise
$$
2r+w=2\min(2r,w)+|w-2r|,\qquad |w-2r|=\nu_p(F_hc_h).
$$
The leading terms at different shifts are disjoint except possibly at 2 between the endpoints. There the smaller leading term costs at most $2\log(4Z)+O(1)$ in logarithmic size. Indeed if the pair endpoint is a rise with $r=1$ the leading term is at most four, and with $r>1$ both valuations at $k$ are one. For a strict fall at that endpoint the only overlap with a large valuation at $k$ is with $m$, covered by (2) of the main note. Equality of exponents gives a zero leading term there.

The overall excess over $\sum_{p\in S} E_p\log p$ is therefore at most
$$
\log g+3\log(c_i c_j)+\log Z+2\log(4Z)+O(1)
\le6\log Z+O(1),
$$
using $g\le2d$ and $d^2c_ic_j<Z$. This proves (2) since $232/175+6/100<7/5$. For $\log Z=o(x)$ let $l$ tend to infinity after the height limit.

Finally suppose there are exactly eight changes. Each of the four retained rising primes contributes $E_p\log p>(4/5)x$ by (1) of the main note. Each of the other four contributes more than $(9/10)x$ by the disjoint singleton bounds in §2 there. Two of these primes in $S$ would contribute more than $(8/5)x$, contradicting (1) with $l=8$ for sufficiently large $M$. This also proves that the second smallest changing prime tends to infinity along any such sequence. The conclusion applies to $s=1$ with no requirement that the bases of $a,b$ be fixed.
