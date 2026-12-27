# Quadratic reciprocity separates the two signs

Use [the main note](README.md) with $T=8$. In particular $s$ is odd, so $D=\operatorname{sf}(ab)>1$, where $\operatorname{sf}$ keeps precisely the primes of odd exponent. These are exactly the primes where the signed change at $k$ is $2\bmod 4$. For each $h=i,j$ put
$$
e_h=\operatorname{sf}(X_hY_h)=2^\epsilon E,\quad D=2^\delta D_o,
\qquad P_\pm=\gcd(E,b\pm a),
$$
with $E,D_o$ odd. Then $E=P_+P_-$, a coprime product. Indeed every odd prime of $E$ divides $g_h$, hence $\Delta$, and is coprime to $g$.

Write $\chi_4(t)=(-1/t)$ and $\chi_8(t)=(2/t)$ using Jacobi symbols for positive odd $t$, with both values one for $t=1$. Then
$$
\boxed{\chi_4(P_+)=\chi_8(E)^\delta\chi_8(D_o)^\epsilon
(-1)^{((D_o-1)/2)((E-1)/2)}.} \tag{1}
$$
In fact every odd $p\mid E$ sees $D$ in the square class of $ab$, hence that of $-1$ on the plus sign and $1$ on the minus sign. Thus $(D/E)=\chi_4(P_+)$. Conversely each odd prime of $D_o$ divides $g$ by matching at $k$, and the entries at $h$ both reduce to $h-k$, a nonzero residue. Consequently $(e_h/D_o)=1$. Quadratic reciprocity yields (1).

## An odd row

If $n,m$ are odd take $h=-k$, the other endpoint. Then $a,b$ are odd, $8\mid\Delta$, and $e_h\equiv1\bmod8$. If $n,m$ are even take $h=0$. In this case $e_h\equiv1\bmod8$ unless the endpoint divisible by four switches sides, when $e_h\equiv7\bmod8$.

Here is a short check for even endpoints. Write $U,V$ for the odd centers in either order and $W_0=UV$. For an odd $Q=(U+\sigma)/2$ with $\sigma=\pm1$ we have $(W_0/Q)=1$ by matching and $(Q/W_0)=(\sigma/W_0)(2/W_0)$. If $U,V$ agree modulo four, reciprocity gives $(2/W_0)=1$, so $W_0\equiv1\bmod8$. Otherwise take $U\equiv3$ and $V\equiv1\bmod4$. Applying the two tests to $(U-1)/2$ and $(V+1)/2$ gives
$$
(2/W_0)=-\chi_4((U-1)/2)=\chi_4((V+1)/2).
$$
Of the four possibilities modulo eight, only $(U,V)\equiv(7,1)$ satisfies both. Odd square factors have residue one modulo eight, proving the assertion for $e_0$.

Thus in the nonswitch case $P_+\equiv P_-\equiv1\bmod4$ **separately** in the specified odd row. In the switch case $\chi_4(P_+)=\chi_4(D_o)$ and $\chi_4(P_-)=-\chi_4(D_o)$. This calculation concerns primes with odd changes at $h$ and uses the half-changes at $k$.

## Consequences when there are exactly eight changes

At the specified odd row precisely three primes change, a fall and one rise of each sign. Indeed all eight witnesses are already accounted for, and no odd prime can occur in two different rows. Also $e_h>1$, since two square ratios would give the same quadratic field for that pair at both centers, excluded by [PR 111, §1](https://github.com/mateocebrian2-afk/erdos-850-research/blob/fd46b81775dd3b2db74d10db22ee96325576c286/gap-split/LOWER.md).

For example, without a switch, if both rising primes are $3\bmod4$, the following are necessary.

* If the falling prime is $1\bmod4$, both rise changes are even. The fall change is odd and its prime is $1\bmod8$.
* If the falling prime is $3\bmod4$, only the fall and the rise of the same sign have odd changes. Those two primes are congruent modulo eight.

Indeed the number of $3\bmod4$ primes with odd change is even in each sign. Use $e_h\equiv1\bmod8$ and $e_h>1$ to finish. These restrictions apply even when $s=1$.
