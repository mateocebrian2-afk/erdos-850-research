# Parity and the switch between endpoints

Use the notation of [the main note](README.md) at sufficiently large heights. Write
$$
a=(C-A)/2,\qquad b=(E-B)/2 .
$$
These are signed integers, since $nm$ is a square. We first prove
$$
\boxed{b\text{ is odd}} \tag{1}
$$
for either small prime $p$. By [PR 115, PARITY §§1–2](../gap-escape/PARITY.md), 5 is absent and $5\mid M-N$. Indeed if $n,m$ were different modulo 5, their ratio being a square would force opposite residues, with just one of them in $\{k,2k\}$ modulo 5. This would give divisibility by 5 at exactly one of a pair of matching entries.

Now $p^{2a}Q^{2b}=m/n\equiv1\bmod5$. If $b$ were even then $p^{2a}\equiv1\bmod5$ so $a$ would be even, since $2,3$ have order four modulo 5. But $H/n=p^a Q^b$ would be a rational square, making $(n/t)(H/t)=(n/t)^2(H/n)$ a square. This contradicts [PROOF §2](PROOF.md). This also follows from the oddness of the gcd of half-changes in [PR 114](../gap-square/README.md).

## 1. When 2 is selected at the square endpoint

Let $p=2$ and let $G$ be even. In particular $G=0$ is allowed. Both placements of $f$ in the power obstruction are essential here. We have
$$
H=2^{(A+C)/2}3^G Q^{B+b}.
$$
If $B$ were odd, (1) would make $B+b$ even. Depending only on the parity of $(A+C)/2$, either $H$ or $H/2$ would then be a square. Both are excluded by taking $t=1$ and $t=2$, respectively, in PROOF §2. Hence $B,E$ are even and $B-E\equiv2\bmod4$.

Choose $t=1$ if $A$ is even, $t=2$ otherwise. Both $n/t,m/t$ are integer squares. If $k=1$ then $U=n/t$ is a square with positive residue at the two rises at $f$, also excluded by PROOF §2. Thus $k=-1$.

A switch means one of $n,m$ has 2-adic valuation one and the other has valuation at least two. This would give $t=2$, and the odd part of the valuation-one entry would be a square, hence $1\bmod4$. But in a switch the odd part of either entry at $k$ is $k\bmod4$ by [PR 115, PARITY §3](../gap-escape/PARITY.md). This contradiction excludes both orientations. The result uses no assumption on where the four retained rises fall relative to exact doubling.

## 2. Further consequences when $G=0$

Keep the choice of $t$ in §1. Since 5 is absent, $N$ and $M$ are both $2$ or both $-2$ modulo 5. As $k=-1$, $n,m$ are both 1 or both 2 modulo 5. The square condition implies $n/t\equiv m/t\equiv1\bmod5$.

Exactly one of $B,E$ is divisible by four. In that entry the power of $Q$ is 1 modulo 5. The remaining factor after division by $t$ is a power of 2 which must then also be 1 modulo 5. Its exponent is a multiple of four. Thus one of $n/t,m/t$ is a fourth power. At the position at distance $t$, each odd prime divides a number of the form $z^4+1$, so each is $1\bmod8$.

Since $G=0$, both squares $n/t,m/t$ are 1 modulo 3. Therefore the position at distance $t$ has no 3, and the position at the other distance $t'=3-t$ has a common power $3^h$ with $h\ge1$. For this other position $n/t',m/t'$ are integral monomials in $2,Q$ and congruent to $-1\bmod 3^h$. Let $J'$ be the half-determinant from [ORDERS §1](ORDERS.md) for $t'$. The two exponent rows for $n/t', H/t'$ have determinant of absolute value $J'$ and both monomials are signs modulo $3^h$. For $H/t'$ this follows by squaring. The adjugate identity yields $2^{2J'}\equiv1\bmod 3^h$. By ORDERS §1 we have $3\nmid J'$, hence $h=1$ by lifting on $4^{J'}-1$.

## 3. The other small prime

For $p=3$, $u=2$, let $t_0$ be 1 for even $G$ and 2 for odd $G$. Then $H/t_0$ has even exponent at 2. If $B$ is odd, $B+b$ is even by (1), so $(A+C)/2$ must be odd by the nonsquare conclusion. If $B$ and $A$ are both even, $n/t_0$ is a square, forcing $k=-1$ as before. These conditions do not eliminate the whole $p=3$ branch.
