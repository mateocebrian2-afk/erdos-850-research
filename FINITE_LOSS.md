# Effective finiteness in the two-prime loss case of Erdős #850

Mateo Cebrián Fraile · 23 December 2026 · Proposed proof for independent review

Let $x<y$ be positive integers with the same prime divisors at each corresponding offset $0,1,2$. Suppose the two endpoints divide, the middle does not divide, and the multiplier $K$ is odd with exactly two distinct prime factors. Explicitly,
$
 x\mid y,\qquad x+2\mid y+2,\qquad x+1\nmid y+1,
 \qquad K=\frac{y-x}{\operatorname{lcm}(x,x+2)}
$$with no restriction on the multiplicities in $K$.

**Claim.** Only finitely many such pairs exist, effectively. With $m=x+1$, $n=y+1$ and $W$ as defined below, the proposed bounds are
$$
 \log W<190000,\qquad \log\log n<761000.
$$
All logs are natural unless a base is given. The numerical bounds are much too large for exhaustive search. This leaves existence in this family open. Combining with the separate computer-assisted exclusion of the divisible middle in [PR 25](TWO_ODD_POWERS.md) would give finiteness for the same endpoint hypotheses without the middle nondivisibility assumption.

**Idea.** The two endpoint quotients are large and have ratio exponentially close to 1 in the height $\log m$. Outside the primes of $W$, their product divides a common divisor $D$. A short relation between two powers modulo $D$ saves a factor $\sqrt W$ in its logarithmic height. In a product estimate of Matveev the primes of $W$ cost only $W^{o(1)}$. The remaining cost is controlled by the Runge bound of [PR 28, Section 3](PAIRED_ROOTS.md). This works even when the ratio $a/(T/2-a)$ tends to zero. It does not use PR 29, the finite exclusions through $10^{300}$ or any proposed general height threshold for #850.

## 1. Reduction and parity

We recall the argument of [PR 25](TWO_ODD_POWERS.md) for this branch. The gap is even. Odd $K$ forces even endpoints, hence odd $m,n$ and
$$
 n-m=K(m^2-1)/2.
$$
Every prime of $m$ divides the gap and so divides $K$. One center valuation must decrease by $m\nmid n$ and another must increase by $n>m$ and support equality. Thus both primes occur. At each the valuation of the gap equals the valuation of $K$. Grouping the powers at the increasing and decreasing primes respectively, we have
$$
 K=A^aB^b,\quad m=KQ,\quad n=KZ,\quad Z=A^T,\quad Q=B^R,\qquad
 2Z=m^2+2Q-1. \tag{1}
$$
Here $A,B$ are powers of distinct odd primes. We absorb common exponent factors into the bases so $\gcd(a,T)=\gcd(b,R)=1$, all exponents positive. Write $v=b+R$. With $P=A^a$ we have $Z>m^2/2>P^2$, hence $P^2\mid 2Q-1$. Thus $Q>P^2/2$, $m>3P^3/2$, $Z>P^6$ and $T>6a$.

For $\epsilon=\pm1$ put
$$
 C_\epsilon=\frac{n-\epsilon}{m-\epsilon}=1+K(m+\epsilon)/2.
$$
These are coprime since their difference is $K$ and both are 1 modulo $K$. Exactly one is even. For each odd prime $\ell\mid C_\epsilon$, matching supports give $m\equiv n\equiv\epsilon$ and then
$$
 K\equiv-\epsilon,\qquad Z\equiv Q\equiv-1\pmod\ell. \tag{2}
$$

For completeness let $m\equiv\sigma\bmod 4$, $\sigma=\pm1$ and $w=\nu_2(m-\sigma)=\nu_2(n-m)$. We have $w\ge3$. Indeed $mn\equiv1\bmod4$. Choose an endpoint of $m$ of the form $m+s=2H$, $H$ odd and $s=\pm1$. All primes of $mn$ divide both centers, and at primes of $H$ both centers equal $-s$. Jacobi reciprocity gives $(H/mn)=(mn/H)=1$ and $(2H/mn)=(s/mn)=1$. Thus $mn\equiv1\bmod8$, giving the assertion.

If $C_\sigma$ were a power of 2, it would exceed $m+1\ge 2^w$. Multiplying its formula by $Q$ gives
$$
 Q\equiv -m(m+\sigma)/2\equiv -1+2^{w-1}\equiv Z\pmod{2^w}.
$$
The last equality uses $n-m=K(Z-Q)$. This residue is 3 modulo 4 and has order two, so $R,T$ are odd and $A,B$ have this same residue (odd powering is bijective on the units). Since $m=A^aB^{b+R}\equiv\sigma$ and this residue is neither sign modulo $2^w$, we get $\sigma=1$ and $a+b$ odd. But at an odd prime of $C_{-1}>1$, raising $K$ to the odd exponent $TR$ gives $-1$ by (2), although $K\equiv1$.

Hence odd primes occur on both sides. By (2) the 2-parts of the orders of $A,B$ modulo any such prime have sizes $2^{1+\nu_2(T)},2^{1+\nu_2(R)}$. For $A^a,B^b$ the corresponding valuations are
$$
 \max(0,1+\nu_2(T)-\nu_2(a)),\quad \max(0,1+\nu_2(R)-\nu_2(b)).
$$
If the maximum is at most 1, the sign of their product is fixed because each 2-component is then fixed. If unequal and the maximum exceeds 1, the product cannot be a sign. Thus the valuations are equal and exceed 1. By reduction $a,b$ are odd, $T,R$ even with equal 2-adic valuation. Every odd prime of either quotient is 1 modulo 4 by (2).

Define
$$
 h=\gcd(T,R),\qquad i=T/h,\quad j=R/h,\qquad
 W=hij+aj+3bi=\frac{TR+aR+3bT}{h}.
$$
Both $i,j$ are odd. We will use $T,v\le W<3Tv/h$ and $K^{hij}=Z^{aj}Q^{bi}$.

## 2. Separating the primes of the quotients

Put $D_\epsilon=\gcd(C_\epsilon,m-\epsilon)$ and $D=D_1D_{-1}$. These two divisors are coprime and $D\ge2$. Since $R$ is even, $K\equiv m\equiv\sigma\bmod4$, and $w\ge3$ gives $C_\sigma\equiv2\bmod4$. Thus $D$ has 2-part exactly 2. At the odd part of $D_\epsilon$, (2) holds modulo the entire odd part by the same calculation with $m,n\equiv\epsilon$. Squaring and combining with the congruence modulo 2 gives
$$
 A^{2T}\equiv B^{2R}\equiv (A^aB^b)^2\equiv1\pmod D. \tag{3}
$$

Every prime of $C_\epsilon/D_\epsilon$ divides $W$. Indeed it is odd. Write $d=\nu_\ell(m-\epsilon)\ge1$ and $u=\epsilon m-1$. As $\ell^{d+1}\mid C_\epsilon$, modulo $\ell^{d+1}$ we have
$$
 K\equiv-\epsilon(1-u/2),\quad n\equiv\epsilon,\quad
 Z\equiv-(1+u/2),\quad Q\equiv-(1+3u/2).
$$
Insert these in $K^{hij}=Z^{aj}Q^{bi}$. The signs cancel since $h$ is even and $aj,bi$ are odd. As $u^2$ vanishes, this gives $Wu/2\equiv0$, proving the assertion. This is the first-order part of [PR 27](LOSS_LIFT.md).

Consequently for a set $S$ of distinct primes congruent to 1 modulo 4, with $\prod_{\ell\in S}\ell\mid W$,
$$
 1+\Lambda=\frac{C_1}{C_{-1}}=\frac{D_1}{D_{-1}}\prod_{\ell\in S}\ell^{e_\ell},
 \qquad 0<\Lambda=\frac K{C_{-1}}<\frac3m. \tag{4}
$$
Here $e_\ell$ are nonzero signed exponents. Each has absolute value at most $3L$ for $L=\log m$ because $C_\epsilon<m^2$. The rational factor is different from 1 by coprimality and $D\ge2$.

## 3. A short relation modulo the full common divisor

The subgroup generated by $A^2,B^2$ modulo $D$ has order at most $h$. Indeed by (3) it is a quotient of
$$
 ((\mathbb Z/T\mathbb Z)\times(\mathbb Z/R\mathbb Z))/\langle(a,b)\rangle.
$$
The element $(a,b)$ has order $\operatorname{lcm}(T,R)$ by the two coprimalities. This proves the bound, even for composite $D$.

Set $U=\log A$, $V=\log B$. Consider all residues
$$
 A^{2s}B^{2t}\pmod D,\qquad
 0\le s\le\lfloor\sqrt{hV/U}\rfloor,\quad
 0\le t\le\lfloor\sqrt{hU/V}\rfloor .
$$
There are strictly more than $h$ input pairs, even if a floor is zero. Two give the same residue and distinct positive integers by unique factorization. Their nonzero difference has absolute value less than $\exp(4\sqrt{hUV})$ and is divisible by $D$. Now $TU<2L$ since $Z<m^2$, and $vV<L$ by (1). Thus
$$
 \boxed{\log D<4\sqrt{hUV}<\frac{10L}{\sqrt W}.} \tag{5}
$$
In the last inequality we used $W<3Tv/h$ and $4\sqrt6<10$. Keeping the two side lengths different is important when $T$ and $v$ have very different sizes.

## 4. Controlling the remaining logarithm

We use the explicit auxiliary-polynomial estimate proved in [PAIRED_ROOTS.md, Section 3](PAIRED_ROOTS.md#3-an-effective-upper-bound-from-the-integer-equation). Its integer equation holds by (1) with $X=A^2,Y=B^2,t=T/2,r=R/2,d=t-a$, so $t>3a$ and $v>2r$. That section gives $Y\le2^H$. We record a coarse bound on the formula there, to make the numerical cutoff reproducible.

In the notation of that section only, write $L_0=v\lceil t/a\rceil$ for its $L$, and $D_0=d(L_0+1)$ for its dimension bound. For $W\ge 10$, set $u=\log W$. Then
$$
 L_0\le vt,\quad N\le 2W^3,\quad k_*\le2t,\qquad
 \frac{D_0}{N-D_0}\le72 W.
$$
Here $tv-rd>tv/2$ and $N-D_0\ge tv/36$ by the count there. The ceiling binary logarithms in its formula are all at most $6u$ since their arguments are at most $2W^3$. Substitution gives
$$
 E\le 50Wu,\quad P\le4000W^2u,\quad H\le10^4W^3u.
$$
As $X^d<Y^v$ by (1), $m^2=X^aY^v<Y^{vt/d}$ and $t/d<3/2$. Consequently
$$
 L\le 10^4 W^4 u. \tag{6}
$$
In particular this is a bound for fixed exponents independent of the prime bases.

## 5. Finiteness

Use [Matveev's estimate as stated by Luca and Oyono, INTEGERS 13 (2013), A33, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3) for the nonzero product minus 1 in (4), over the rationals. For $f=|S|$, $t_0=f+1$, one can take the heights $\log\ell$ and $\log D$, since the logarithmic height of $D_1/D_{-1}$ is $\log\max(D_1,D_{-1})$. Take the exponent bound $3Lt_0$, allowing an extra factor $t_0$. With (4) and (5) this gives
$$
 \frac L2<-\log\Lambda
 <1.4\cdot30^{t_0+3} t_0^{4.5}(1+\log(3Lt_0))\log D\prod_{\ell\in S}\log\ell,
$$
hence
$$
 \sqrt W<3\cdot10^7\,t_0^{4.5}(1+\log(3Lt_0))
 \prod_{\ell\in S}(30\log\ell). \tag{7}
$$
Indeed $20\cdot1.4\cdot30^4<3\cdot10^7$ and $L>2\log 3$.

For any fixed $\delta>0$, all sufficiently large primes satisfy $30\log\ell\le\ell^\delta$. The finitely many smaller primes enter the product only once. Thus it is $O_\delta(W^\delta)$. By (6), the other factors on the right of (7) are at most a fixed power of $\log W$ for large $W$. Taking for instance $\delta=1/4$ bounds $W$ effectively. Then (6) bounds $m$ and $n=KZ<m^3$. This proves finiteness without the numerical certificate.

## 6. An explicit, very large cutoff

The [integer and rational certificate](loss_constant.py) proves
$$
 \sum_{p\equiv1\bmod4,\ p\ {\rm prime}}
 \max\{0,\log(30\log p)-(23/50)\log p\}<7400. \tag{8}
$$
Indeed $30\log x/x^{23/50}$ is decreasing and below 1 from $2^{19}$ onwards. The sieve covers all 21,658 primes congruent to 1 modulo 4 below that threshold. For $x=2^k(1+z)/(1-z)$ with $0\le z\le1/3$, bound the logarithm by $k\log 2+2(z+z^3/3+z^5/5)$ with error at most $2z^7/(7(1-z^2))$. The code encloses $\log 2$ separately and rounds each positive upper contribution up to a multiple of $10^{-6}$. The sum is at most $7392.507518$.

If $u=\log W\ge190000$, then $t_0\le1+u/\log5\le u$ and (6) gives $1+\log(3Lt_0)<10u$. Taking logs in (7) and applying (8) gives
$$
 \frac{u}{25}<\log(3\cdot10^7)+4.5\log u+\log(10u)+7400.
$$
The opposite strict inequality holds at $190000$, and the derivative of the right side is $5.5/u<1/25$ thereafter. Thus $\log W<190000$. From (6) and $n<m^3$ we obtain $\log\log n<761000$ for $W\ge10$. In fact $W\ge T+3b\ge 11$ by its definition and $T>6a$.

**Two excess primes.** If the set $S$ in (4) has at most two members, then $\log W<90$. Indeed if $u\ge90$, then $t_0\le3$, $1+\log(3Lt_0)<10u$ by (6) and the product in (7) is at most $225u^2$ by the arithmetic-geometric mean inequality for two primes (the cases of zero or one are immediate). Thus
$
 e^{u/2}<3\cdot10^7\cdot3^5\cdot10\cdot225\,u^3.
$
This fails at $90$ already, as certified below, and $e^{u/2}/u^3$ increases thereafter. Hence every larger $W$ needs at least three distinct primes in the two excess quotients combined.

Run **python3 loss_constant.py** with Python 3.9 or later and assertions enabled and compare with [the log](loss_constant.log). The extra [structural tests](audit_finite_loss.py) check small instances of the order calculation, the local expansion and the height estimates. See [their output](audit_finite_loss.log). These computations do not verify the general proof.

## 7. What remains

The argument yields a finite search region for this family only. It gives no practical enumeration of that region and no proof of emptiness. A potential next step is to exploit (7) with the actual prime divisors of $W$, together with the separate endpoint valuations in [PR 28](PAIRED_ROOTS.md), to remove tuples before high-precision lifting. Extending the short-relation method to multipliers with more prime factors requires new control of the number of independent relations.
