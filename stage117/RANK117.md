# Shared periods and the number of linear constraints

Use the notation of [Stage 116](../stage116/README_ETAPA116.md). Fix $P=uvDE>0$, $v>0$, a residue $z$ passing the layer modulo $P$, and the three normalized targets $T_i$. Consider lifts $w\equiv z\bmod vP$ passing the layer at a multiple $M$ of $P$.

## Active primes

Let $S_i$ be the set of primes of $\gcd(T_i(z),P)$ and $S$ their union. For a lift and a representative $n_i$ of the target in row $i$, every prime of $n_i$ divides $B_i$, where $B_0=B_2=E$ and $B_1=D$. Hence it divides $P$. Since $n_i\equiv T_i(w)\equiv T_i(z)\bmod P$, its prime set equals $S_i$. Disjointness of the target gcds gives

$$
 \sum_{i=0}^2 |S_i|=|S|\le\omega(DE).
$$

Thus a fixed internal residue needs only one column per active prime, even when both endpoint bases have many prime divisors. See [SupportRank117](SupportRank117.lean).

## A prime shared by the exterior group orders

Choose a prime $\ell$. Take distinct exterior primes $p_1,\ldots,p_t$ outside $P$ such that $\ell\mid p_j-1$ for every $j$ and $\prod_j p_j\mid M$. At each $p_j$ choose a surjective homomorphism from its unit group to the additive group of $\mathbb F_\ell$. Write $\beta(n)$ for the resulting $t$-component vector. Extend each coordinate by zero on nonunits. [PrimeRank117](PrimeRank117.lean) and [JointRank117](JointRank117.lean) prove existence and joint surjectivity on units via cyclicity and the Chinese remainder theorem.

Optionally choose an internal vector $\alpha(n)$ with values in $\mathbb F_\ell^I$ at any period $s\mid P$. Both vectors must be additive under multiplication of numbers supported on $DE$. For example one can use characters at primes of $u$ since $u$ is coprime to $DE$ for reduced steps. The empty internal vector is always allowed.

For $q\in S_i$, put $\alpha(q)$ and $\beta(q)$ in block $i$ of their respective three-row arrays, with zero elsewhere. Call the resulting paired column $C_q$. Let $V$ be the span of these columns, $R$ its projection onto the internal coordinates, $r=\dim R$, and

$$
 W=\{b:(0,b)\in V\}.
$$

The internal target $a=(\alpha(T_i(z)))_i$ is fixed. Every lift must have

$$
 \left(a,\big(\beta(T_i(w))\big)_i\right)
   =\sum_{q\in S} e_q C_q \in V ,
$$

where $e_q$ is the exponent in the unique assigned row, reduced modulo $\ell$. Each exponent is shared across all auxiliary primes. See [ColumnRank117](ColumnRank117.lean) and [LayerRank117](LayerRank117.lean).

## Exact count and independent equations

When the fiber over $a$ is nonempty, choose one vector $b_0$ in it. The entire linear test is then $b-b_0\in W$. Rank-nullity gives $\dim W=\dim V-r$. Hence exactly $\ell^{\dim V-r}$ vectors pass the linear test. The dimension of the space of linear equations $\varphi(b)=\varphi(b_0)$ valid on the fiber is

$$
 \boxed{3t+r-\dim V\ \ge\ 3t+r-|S|\ \ge\ 3t+r-\omega(DE).}
$$

The equations come from the annihilator of $W$. Their simultaneous satisfaction is equivalent to membership in the fiber. Moreover every coefficient of a linear combination can be lifted to a positive integer above any prescribed lower bound by adding multiples of $\ell$. This realizes precisely the selected character data by powers of the active primes. See [LinearRank117](LinearRank117.lean), [CountRank117](CountRank117.lean), [MainRank117](MainRank117.lean) and [ExactRank117](ExactRank117.lean).

For the [47 and 139 example](../stage116/MainPair116.lean), taking $\ell=23$, $t=2$, and the empty internal vector gives at least three independent equations because there are only three active primes. Each base raised to the sixth power has order 23 in either residue field, and 23 occurs to the first power in each group order. On these sixth powers the characters therefore retain the full common-period condition. Stage 116 separately forces divisibility of the exponents by six and applies the quadratic identities to prove incompatibility.

**Scope.** The count is exact at the level of the chosen characters. It is an upper bound on the number of character vectors realized by genuine layer lifts. The quadratic rows depend on the same variable, so counting linear equations alone cannot establish disjointness. No independence or equidistribution of polynomial values is assumed.

## A limitation of bounded indices

The following character-sum argument is **outside Lean**. The gluing implication from the resulting local hypothesis to a full rooted layer is checked in [AttachRank117](AttachRank117.lean) and [SurviveRank117](SurviveRank117.lean).

Take $p\nmid P$ with $u\not\equiv4v\bmod p$. For three subgroups $H_i$ of $\mathbb F_p^\times$ of indices $d_i$ and arbitrary nonzero $a_i$, put $J=d_0d_1d_2$. Then the number of $x\bmod p$ for which $Z_i(x)\in a_i H_i$ for all three positions is at least

$$
 \frac{p-6-(J-1)(5\sqrt p+4)}{J}.
$$

In particular every such choice of cosets is possible if $p>36J^2$.

**Proof.** With $X=x+1$, the quadratics are $uX(X+1)+v$, $u(X^2-1)+v$ and $uX(X-1)+v$. Their discriminants are $u(u-4v)$ at either endpoint and $4u(u-v)$ in the center. All are nonzero under the stated assumptions. They have disjoint roots even over the algebraic closure, since a common root would force $X$ to equal $0$, $1$ or $-1$ by subtraction and the corresponding common value would be $v$. The prime $p$ is odd because $2\mid P$.

Remove the at most six roots from the sum over $x$. Expand each coset indicator by orthogonality using the $d_i$ characters trivial on $H_i$. The trivial term contributes at least $p-6$ before division by $J$. Express the three characters of each remaining term as powers of one character of order $p-1$, with exponents between zero and $p-2$. Their product on the three polynomials is that character on the product of the corresponding powers, times a constant of absolute value one. At least one exponent is positive. Its roots are simple before taking powers and occur in no other factor, so this product cannot be a constant times a $(p-1)$-st power. The [multiplicative Weil bound, Theorem A.1](https://link.springer.com/article/10.1007/s40879-021-00521-5) bounds the complete sum by $5\sqrt p$. At most four omitted roots of polynomials with exponent zero can change the sum. The triangle inequality gives the displayed estimate.

**Consequence for character tests.** If the additional test at each exterior prime records only a character of order $\ell$, every triple of character values can be prescribed at every such $p>36\ell^6$. Any finite set of these additional character tests can be met simultaneously by CRT while preserving the original residue modulo $vM$. Indeed, keep the old supported representatives $n_i$ and prescribe the cosets of $c_i n_i$ for $Z_i$ at each new prime, where $c_i=\gcd(Z_i(z),v)$ stays fixed. All new polynomial values are units, so the zero patterns also agree. Thus increasing the number of sufficiently large primes at one fixed character order cannot by itself create a new obstruction. Full multiplicative residues can contain additional information.

**Consequence for a full layer.** Suppose $P\mid M$ and a fixed triple $(q_0,q_1,q_2)$ works at $M$ in the sense of [Stage 116](../stage116/Anchors116.lean). For a prime $p\nmid M$ as above take

$$
 M_i=M/q_i^{\nu_{q_i}(M)},\qquad
 H_i=\langle q_i^{\varphi(M_i)}\bmod p\rangle.
$$

If $p>36J^2$ for the indices of these particular subgroups, the same triple works at $Mp$. Multiplication by any nonnegative power of $q_i^{\varphi(M_i)}$ preserves the old row modulo $M_i$ by Euler's theorem, and preserves zero modulo the entire $q_i$-part by the rooted hypothesis. The coset result supplies one $x$ for all adjusted representatives. CRT gives $w\equiv z\bmod vM$ and $w\equiv x\bmod p$. The new prime divides neither the denominators nor the adjusted representatives. Consequently all layer conditions persist, including the zero patterns and the full anchor powers.

In particular, for a minimal obstruction under adjoining one exterior prime at its first power, either $p\mid u-4v$ or the product of the three indices must satisfy $J\ge\sqrt p/6$. The indices depend on $M$ and can change when another prime is adjoined. This conclusion alone gives no uniform bound on the size of an obstructing prime.

## A necessary condition independent of the depth parameter

The regular-prime implication of [Minimal117](Minimal117.lean) also gives an order test outside Lean. Take a least positive obstructing multiplier $W$, one of its regular prime divisors $p$ with $p\nmid u-4v$, and $A=P(W/p)$. Let $m_i$ be the order of $q_i$ modulo $p$ and let $R_i$ be the largest divisor of $m_i$ coprime to $A\varphi(A)$. Then

$$
 R_0 R_1 R_2 \ \le\ \frac{6(p-1)^3}{\sqrt p}.
$$

Indeed $M=A^{4b}$ for the depth used in the theorem. Since $\varphi(M_i)$ divides $\varphi(M)$, which divides $\varphi(A)A^{4b}$, the order $m_i/\gcd(m_i,\varphi(M_i))$ of the correcting generator is a multiple of $R_i$. Thus $J\le(p-1)^3/(R_0R_1R_2)$. The opposite inequality $J\ge\sqrt p/6$ follows from the failure to hit all cosets. This test can exclude a candidate prime without constructing $M$. The test still depends on the other prime divisors of $W$.
