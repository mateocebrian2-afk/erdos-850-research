# The exact threshold for strict polynomial growth at two positions

25 December 2026 · Erdős #850 · Proposed proof for review

This note studies the construction in [SEVEN.md](SEVEN.md). It separates the existence of useful polynomials, simultaneous nonvanishing and the finite computations needed for an unconditional exclusion. All vector spaces below are over the rationals.

## 1. Statement

Use the polynomials
$$
 R=1+(Z-1)H/2,\qquad U=1+(Z+1)H/2.
$$
For $0<t<1$ put $c=t(1-t)$ and $d(F)=\max(it+j(1-t))$ over the monomials $Z^iH^j$ with nonzero coefficient in $F$. For $\lambda\ge1$ define the two orders $r(F),s(F)$ by taking the smallest weight $i+\lambda j$ of a nonzero term $A^iS^j$ in the two expansions
$$
 F\left(2A-1,\frac{1-S}{1-A}\right),\qquad
 F\left(1-2A,-\frac{1-S}{1-A}\right).
$$
Multiplying by $(1-A)^{\deg_H F}$ leaves these orders unchanged. Each order is additive on products, since the nonzero terms of minimum weight multiply without annihilating one another. The degree $d$ is additive for the same reason using maximum weights. Both orders are finite on nonzero polynomials by the invertible rational changes of coordinates.

Call the desired inequality
$$
 \lambda d(F)< r(F)+s(F). \tag{1}
$$
This is the strict exponent comparison from the size and divisibility test. It permits different orders at the two points and imposes no parity restriction.

**Theorem.** If $\lambda<2/c$, there are two coprime nonzero integer polynomials satisfying (1). If $\lambda\ge2/c$, no nonzero polynomial satisfies (1).

In particular the threshold uniform in $t$ is exactly **8**, attained at $t=1/2$. This concerns the strict exponent comparison. It does not rule out using constants at equality, additional congruences or information on the third position.

## 2. Restricting to the two curves

Suppose first $F$ has neither $R$ nor $U$ as a factor. Put $D=d(F)$, $I=\lfloor D/t\rfloor$ and $J=\lfloor D/(1-t)\rfloor$. On $R=0$ substitute $H=-2/(Z-1)$ and multiply by $(Z-1)^J$. This gives a nonzero univariate polynomial of degree at most $I+J$. Nonvanishing follows from primitivity and linearity of $R$ in $H$. Its zero at $Z=-1$ has multiplicity at least $r(F)$, with multiplicity zero allowed. Indeed setting $S=0$ in the first expansion removes all terms involving $S$, and the denominator cleared on this curve is a unit at the point. The same argument on $U=0$ uses $H=-2/(Z+1)$ and $Z=1$. Hence
$$
 r(F),s(F)\le I+J\le D/c. \tag{2}
$$

For a nonconstant $F$ equality in both bounds $r(F)=s(F)=D/c$ is impossible. Otherwise $I=D/t$ and $J=D/(1-t)$ are integers. The restrictions before clearing denominators must be
$$
 a\frac{(Z+1)^{I+J}}{(Z-1)^J},\qquad
 a\frac{(Z-1)^{I+J}}{(Z+1)^J}
$$
with the same $a\ne0$, the coefficient of $Z^I$ in $F(Z,0)$. In both Laurent expansions at infinity the coefficient of $Z^{I-1}$ must also be the same. In fact $Z^I H^j$ for $j>0$ exceeds the allowed weight and $H=O(1/Z)$ on either curve. The displayed expressions give opposite coefficients $\pm a(I+2J)$, a contradiction.

We have $d(R)=d(U)=1$, and the order pairs of $R,U$ are $(\lambda,0)$ and $(0,\lambda)$. Thus removing these factors preserves (1). If $\lambda\ge 2/c$, (2) now precludes (1), even for a constant. For $\lambda<2/c$ the strict comparison just proved, together with the orders of $R,U$, gives
$$
 r(G)+s(G)<2d(G)/c \tag{3}
$$
for **every** nonconstant polynomial $G$.

## 3. Counting polynomials and excluding fixed factors

Write $V(D,u,v)$ for polynomials of degree $d\le D$ and orders at least $u,v$, including zero. The monomial count in the degree triangle is $D^2/(2c)+O(D+1)$ by summing the row lengths with an error at most one per row. The same count for the two local triangles bounds the number of linear constraints. Thus for $D,u,v$ nonnegative and $O(N)$,
$$
 \dim V(D,u,v)\ \ge\ \frac{D^2}{2c}-\frac{u^2+v^2}{2\lambda}-O(N+1). \tag{4}
$$
Fix $\lambda<2/c$. Put $d_0=2/\lambda$ and choose $D=(d_0-\eta)N$ for a small fixed $\eta>0$. At $u=v=N$ the leading coefficient in (4) at $\eta=0$ is
$$
 C_0=\frac{2}{\lambda^2 c}-\frac1\lambda>0.
$$
This gives one polynomial satisfying (1). A dimension surplus alone does not ensure a coprime pair. The rest of the proof addresses that issue.

**Upper bound by successive restrictions.** For $D'<0$ the space is zero. For $D'\ge0$ restrict simultaneously to the two curves as in Section 2. The image dimension on each curve is bounded by the degree plus one minus the required multiplicity, truncated below at zero. The kernel consists exactly of $RU$ times $V(D'-2,u'-\lambda,v'-\lambda)$, since $R,U$ are relatively prime and the orders are additive. Negative order requirements impose no constraint. With $[x]_+=\max(0,x)$ iteration gives
$$
 \dim V(D',u',v')\le
 \sum_{j=0}^{\lfloor D'/2\rfloor}
 \sum_{w\in\{u',v'\}_{\rm list}}
 \left[\frac{D'-2j}{c}+1-[w-\lambda j]_+\right]_+. \tag{5}
$$
The inner sum counts the two entries even when equal.

**Avoiding a prescribed nonconstant factor $G$.** Write $d=d(G)$, $r=r(G)$ and $s=s(G)$. Choose $a>0$ with $a(r+s)<\lambda$ and put $k=\lfloor a\eta N\rfloor$. We claim that for all sufficiently small fixed $\eta>0$ and all sufficiently large $N$, some member of $V(D,N,N)$ is not divisible by $G^k$. For otherwise division by $G^k$ injects this entire space into
$$
 V(D-kd,N-kr,N-ks).
$$
To compare dimensions, divide (5) for this last space by $N^2$ and let $N$ tend to infinity. With
$$
 D_*=2/\lambda-\eta(1+ad),\qquad u_*=1-a\eta r,\qquad v_*=1-a\eta s,
$$
the upper limit is at most the sum, for $w=u_*,v_*$, of
$$
 \int_0^{D_*/2}
 \left[(D_*-2x)/c-[w-\lambda x]_+\right]_+\,dx.
$$
These are Riemann sums of continuous piecewise linear functions with vanishing rounding errors. At $\eta=0$ each integrand on $[0,1/\lambda]$ equals $(2/c-\lambda)(1/\lambda-x)$. For small positive $\eta$, the two truncations and the change of endpoint can affect only a segment of length $O(\eta)$ next to $1/\lambda$, where the quantities changed are $O(\eta)$. Thus up to $O(\eta^2)$ we may integrate $(D_*-2x)/c-w+\lambda x$ on $[0,1/\lambda]$. The resulting upper bound is
$$
 C_0-\frac{2\eta}{\lambda c}
    -\frac{a\eta}{\lambda}\left(\frac{2d}{c}-r-s\right)+O(\eta^2).
$$
By (3) this is strictly less, for sufficiently small $\eta$, than the lower limit from (4) for the original space,
$$
 C_0-\frac{2\eta}{\lambda c}+\frac{\eta^2}{2c}.
$$
This proves the claim.

**Getting two coprime polynomials.** Fix one nonzero $F$ satisfying (1) from (4). For its finitely many distinct irreducible factors $G_i$, choose positive $a_i$ so small that $\sum_i a_i(r(G_i)+s(G_i))<\lambda$. Choose a common sufficiently small $\eta$ and then sufficiently large $N$. For every $i$ the elements divisible by $G_i^{\lfloor a_i\eta N\rfloor}$ form a proper linear subspace by the claim. A finite union of proper subspaces cannot cover a vector space over the infinite field $\mathbb Q$ (take the product of nonzero linear forms vanishing on them). Pick a nonzero element outside their union.

Remove all its factors $G_i$, with multiplicity. The total loss in the sum of orders is less than $\lambda\eta N$. Before removal that sum was at least $2N$, and the degree after removal is at most $(2/\lambda-\eta)N$. The remaining polynomial therefore still satisfies (1) and is coprime to $F$. Clearing denominators completes the proof.

## 4. Consequences for two prime-power ratios

For every fixed rational $1\le\lambda<8$, matches with $\Lambda\le\lambda$ have an effective finite height bound. Indeed, after the gap-one exclusion in [SEVEN.md](SEVEN.md), for sufficiently large $P$ both $|z|$ and $|h|$ are at least $(P/4)^{1/\lambda}/2$. Hence $t=\log|z|/\log P$ lies in the compact interval $[1/(2\lambda),1-1/(2\lambda)]$. We may enlarge $\lambda$ slightly below 8 if needed. At each $t$ the theorem supplies a pair, and (1) persists in an open neighborhood. Take a finite cover by smaller closed intervals on which both comparisons remain strict.

On each interval the same valuation argument bounds any nonzero evaluation below by a positive constant times $P^{(r+s)/\lambda}$. The monomial bound is at most the sum of absolute coefficients times $P^{d(F)}$. Both polynomials must therefore vanish for sufficiently large $P$. Coprimality leaves at most finitely many common zeros. For example elimination in each variable gives nonzero univariate polynomials in the ideal, permitting explicit root bounds in both coordinates. These arguments also work if one polynomial is univariate.

For effectiveness one can enumerate rational polynomial pairs, check coprimality and the strict linear comparisons on closed rational intervals until they cover the compact interval. Existence proves termination. The coefficient, exponent and root bounds then give a computable cutoff. A bound on $P$ bounds $R,U$ and both triples by the placement identities. This conclusion gives finiteness for each fixed threshold below 8. The finite exclusion in [SEVEN.md](SEVEN.md) reaches 7. No exclusion throughout $(7,8)$ or finiteness at 8 is asserted.
