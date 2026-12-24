# Projecting a rank-three loss equation onto one integer

24 December 2026 · Erdős #850 · Computer-assisted partial results for independent review

Let $x<y$ be positive starts with equal prime supports at corresponding offsets $0,1,2$. Put $m=x+1$, $n=y+1$. Suppose
$$
 K=A^aB^bC^c,\qquad m=KQ,\quad n=KZ,\quad
 Q=B^R C^S,\quad Z=A^T,\quad n-m=K(m^2-1)/2.
$$
Here $A,B,C>1$ are pairwise coprime odd integers, all exponents are positive, and
$$
 \Delta=cR-bS\ne0.
$$
Thus the primes in $A$ gain exponent, and those in $B,C$ lose exponent in different proportions. The three valuation vectors for $m,n,K$ have rank three since the determinant for $Z,Q,K$ in these bases is $T\Delta$. This lies outside [the rank-two theorem](CENTER_RANK_TWO.md).

**Results.** Define
$$
 g=\gcd(T,R),\qquad \delta=|\Delta|T/g,\qquad U=C^\delta .
$$

* For fixed $U$ there are only effectively finitely many matches, even with no bounds on the other bases or exponents. The relevant endpoint primes divide $U^2-1$.
* If $T$ is even and $QU$ is a square, then **$U>10^6$**. For example, when $T$ is even, $T\mid R$ and $|\Delta|=1$, this excludes **every $C\le10^6$**, irrespective of $A,B$ and the sizes of the exponents. Indeed $R$ is even and $S$ odd, so $QC$ is square and $\delta=1$. The argument applies also after interchanging $(B,b,R)$ with $(C,c,S)$.
* The same computation gives **$Q>10^6$ whenever $T$ is even**, with no square condition on $QU$ and no determinant restriction. This follows by using $Q$ itself in Section 2.

These are restrictions on a family, not a proof of nonexistence for rank three. The bound concerns a projected integer, not the height of either start. No abc inequality is used.

## 1. The projection

The equation reads $2Z=m^2+2Q-1$. Consider the two coprime quotients
$$
 D_\epsilon=\frac{n-\epsilon}{m-\epsilon}=1+K(m+\epsilon)/2,\qquad \epsilon=\pm1.
$$
Their difference is $K$ and both are 1 modulo $K$. At an odd prime $\ell\mid D_\epsilon$ matching supports give $m\equiv n\equiv\epsilon$, and hence
$$
 K\equiv-\epsilon,\qquad Z\equiv Q\equiv-1\pmod\ell .
$$
Eliminate $A,B$ exactly:
$$
 K^{TR/g} Z^{-aR/g} Q^{-bT/g}=C^{\Delta T/g}.
$$
Every factor is a unit at $\ell$. Since a sign is its own inverse, irrespective of the sign of $\Delta$ we have
$$
 U\equiv(-\epsilon)^{TR/g}(-1)^{aR/g+bT/g}\pmod\ell. \tag{1}
$$
In particular all prime divisors of $D_1D_{-1}$ divide $U^2-1$, including 2. For even $T$ the sign in (1) is the same at both endpoints. Here $TR/g$ is the least common multiple of $T,R$.

For completeness let $P$ be the primes of $U^2-1$, $f=|P|$, $L=\log m$. We have $Z<m^2$, $n<m^3$ and the absolute exponents in $D_1/D_{-1}$ are below $5L$ since each quotient is at most $n$. As
$$
 0<D_1/D_{-1}-1=K/D_{-1}<3/m,
$$
[Matveev's inequality in degree one, Luca and Oyono, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3) gives
$$
 L<\log3+1.4\cdot30^3 f^{4.5}\big(1+\log(5L)\big)
             \prod_{p\in P}(30\log p).
$$
Omit zero exponents when applying the theorem, then enlarge the bound since every $30\log p>1$. This gives an effective bound on $L$ for fixed $U$ by monotonicity of $L/(1+\log(5L))$ for $L>1$. It does not bound $U$.

## 2. A more general assertion for the computation

Suppose only that the odd centers have $m=KQ,n=KZ$ with $K,Q>1$ odd, $n-m=K(m^2-1)/2$, equal supports at all three positions and **$Z$ square**. The sets of primes of $Q,Z$ are contained in the support of $K$. Indeed $\gcd(Q,Z)=1$ since a common prime would divide $m$ and $m^2-1$ by the equation. Now use equality of center supports.

Suppose an odd integer $U>1$ satisfies all three conditions below.

1. Every prime of $U$ divides $Q$.
2. $QU$ is a square.
3. For one common sign $\eta=\pm1$, every odd prime of $D_1D_{-1}$ divides $U-\eta$.

We show by the calculation below that $U>10^6$. These conditions hold for the projection in Section 1 under its stated parity and square assumptions. They also hold for $U=Q,\eta=-1$.

Every odd prime of either quotient is 1 modulo 4 since $Z$ is a square congruent to $-1$ there. Write $m\equiv\sigma\bmod4$, $\sigma=\pm1$, and put
$$
 X=D_{-\sigma},\qquad Y=D_\sigma,\qquad Y-X=\sigma K.
$$
Here $X$ is odd, so $X\equiv1\bmod4$. Its formula implies $m\equiv\sigma\bmod8$. Since $Z-Q=(m^2-1)/2$, we get $Q\equiv Z\equiv1\bmod8$ and $K\equiv\sigma\bmod8$. Thus $Y\equiv2\bmod4$. Its odd primes are 1 modulo 4, giving $Y\equiv2\bmod8$, hence $X\equiv1\bmod8$. Both exceed 2. In particular both have nonempty, disjoint odd supports. We also have $U\equiv1\bmod8$. At any prime of $Q$, $2Z\equiv-1$, so $-2$ is a square and the prime is 1 or 3 modulo 8.

The identities from [the quotient calculation](LOSS_ORDERS.md) are
$$
 X+Y-2=K^2Q,\qquad 2XY-X-Y=K^2 Z. \tag{2}
$$
Consequently **$U(X+Y-2)$ and $2XY-X-Y$ are squares**. The first square includes the factor $U$ even when $Q$ is not square. Both $X,Y$ are 1 modulo every prime of $U$. At each odd prime of one quotient the other quotient is 1 by the signs in Section 1.

If $U$ is square then $Q$ is square. The center ratio $Z/Q$ is then a rational square, so $X$ cannot be a square by [pairwise square-class separation](PAIRWISE_SUPPORT_RANK.md). This uses [Størmer's theorem, Klazar, Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf) for the adjacent pair of positions consisting of the center and the endpoint with quotient $X$. For nonsquare $U$ there is no such filter.

## 3. Complete residue enumeration

The programs enumerate the $54,848$ integers $1<U\le10^6$ equal to 1 modulo 8 with all prime factors 1 or 3 modulo 8. For each sign $\eta$ take the primes 1 modulo 4 in $U-\eta$. Assign each to $X$, to $Y$, or to neither, keeping both sides nonempty. This gives $105,166$ assignments. Write $X$ as a product of odd prime powers and $Y$ as twice such a product. No upper limit on the positive exponents is imposed.

Lift each exponent through the periods

$$
 2,4,12,36,72,360,720,1440,4320,21600,43200,302400 .
$$

Every previous period divides the next. At period $M$ try every lift of every residue. A zero residue allows a positive multiple of $M$.

* Enforce the residues modulo 8 and the conditional nonsquare filter from Section 2.
* For every required congruence to 1 modulo $p$ from Section 2, evaluate the relevant side at the representative exponents. Its unknown correction factor belongs to the subgroup generated by $b^M$ for the odd bases $b$ on that side. Raise the representative value to the order of this subgroup and require 1. The factor 2 of $Y$ stays fixed.
* At every odd prime $p$ with $p-1\mid M$ outside the two supports and $U$, both quotient residues are fixed. If they agree, $p\mid K$, so both must be 1. If they differ, $p\nmid K$, so $Q,Z$ are units and both squares from (2) with the indicated factor $U$ must be nonzero squares. Each such prime is tested at its earliest available period.

There are **zero unresolved assignments**. The [first program](rank_three.cpp) uses trial division, recursive assignment, reduction of a common order and Euler's criterion. The [audit](audit_rank_three.cpp) uses factor tables, disjoint subsets, individual multiplicative orders, Cartesian products and precomputed square tables. Both give exactly the same [counts](rank_three.log) at every period. The programs share the mathematical filters. Their agreement cannot detect an error common to the argument.

## Reproduction

From the repository root with C++17:

~~~sh
g++ -std=c++17 -O3 rank_three.cpp -o /tmp/rank_three
g++ -std=c++17 -O3 audit_rank_three.cpp -o /tmp/audit_rank_three
/tmp/rank_three > /tmp/primary.log
/tmp/audit_rank_three > /tmp/secondary.log
diff -u rank_three.log /tmp/primary.log
diff -u rank_three.log /tmp/secondary.log
~~~

For odd $T$ the two signs in (1) need not agree, and $Z$ need not be square. For even $T$ but nonsquare $QU$ the first square test fails as a necessary condition for this particular projection. These limitations leave substantial cases open.
