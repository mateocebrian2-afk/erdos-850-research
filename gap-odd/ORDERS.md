# An injection for the full group of relations of finite order

Use the [main hypotheses](README.md) with $x=\log M$. Choose either ordering $e,f$ of $0,h$ and take $t=|k-f|$. Put
$$
U=n/t,\qquad T=H/t .
$$
Let $\Lambda$ be the row lattice of the four prime-exponent vectors of
$$
U,\ T,\ X_e,\ Y_e
$$
on the union of their supports. Write $\Lambda'=(\mathbb Q\Lambda)\cap\mathbb Z^b$, with $b$ the number of primes in that union. The rows have rank four by [PR 123](../gap-saturation/PROOF.md) modulo 3. By Smith normal form, $I=[\Lambda':\Lambda]$ is the positive gcd of the order-four minors. In particular $I=O(x^4)$.

## 1. Reduction at either retained rise

For each retained prime $q$ at $f$, evaluation of prime monomials induces an injection
$$
\boxed{\Lambda'/\Lambda\longrightarrow\mathbb F_q^\times/\{\pm1\}}.
$$
Indeed, none of the bases is divisible by $q$. All four rows give signs even modulo $q^r$, where $r$ is its lower exponent. This follows from $U,m/t\equiv k$, $T^2=U(m/t)$ and $X_e,Y_e\equiv e-f$ there.

Suppose along an unbounded sequence the kernel contains a class of prime order $l$. Represent it by $z$ with
$$
lz=\sum_{i=1}^4 a_i v_i,\qquad 0\le a_i<l
$$
for the four rows $v_i$, subtracting row combinations as necessary. The coefficients are not all zero. The rational monomial for $z$ reduces to a sign modulo $q$. For bounded $l$ pass to fixed data and apply the single rational branch obstruction in [PR 123, PROOF §2](../gap-saturation/PROOF.md) to this $l$-th root.

If $l\to\infty$, put $B=\lfloor(l-1)^{1/4}\rfloor$. The $l$ distinct multiples of $(a_i)$ modulo $l$ in $[0,l)^4$ occupy at most $B^4<l$ boxes of side $l/B$. Subtract two in one box. Replacing the class by the corresponding nonzero multiple and subtracting rows gives a new representative with $|a_i|<l/B$. Its positive rational monomial $a/b'$ in lowest terms is different from one and satisfies
$$
\log\max(a,b')\le4\log(2M)/B=o(x).
$$
This follows by bounding numerator and denominator separately after raising to $l$. Yet $a/b'\equiv\epsilon\bmod q$ for a sign $\epsilon$, and $(a/b')^l$ is a sign modulo $q^r$, necessarily $\epsilon^l$. Lifting gives
$$
q^{r-\nu_q(l)}\mid a-\epsilon b'.
$$
The divisor is at least $q^r/l>M^{.2}/O(x^4)$ since $l\mid I$, impossible. This proves the injection for both retained primes. Thus the group is cyclic and $2I\mid q-1$ for each of them.

In this switch $I$ is odd. On the columns $3,Q$ the first two rows have determinant $\pm Gd$, odd. Outside $2,3,Q$ the last two rows have rank two modulo 2 by [PR 121 §5](../gap-doubling/README.md), and the first two vanish there. The small odd prime exclusion of PR 123 now implies that every prime factor of $I$ exceeds 97.

## 2. A product at the opposite endpoint

Take $f=h$, so $t=2$ and $e=0$. Replacing $U$ by $W/2$ preserves the lattice, since in additive notation the other entry is $2T-U$. The first two vectors, on $2,3,Q$, are
$$
(0,G,L),\qquad (A,G,L-d).
$$
Their index in their saturation is
$$
J_*=\gcd(GA,Gd,AL)=s_0\gcd(G,AL/s_0),\qquad s_0=\gcd(A,d).
$$
The two center rows are supported on disjoint columns from these. Write $D_0$ for the gcd of their order-two minors. Saturation commutes with this direct sum, so $I=J_*D_0$. A direct sum of two finite groups of these orders can be cyclic only if their orders are coprime. Hence
$$
\gcd(J_*,D_0)=1,\qquad 2J_*D_0\mid q-1
$$
at **both** retained primes of $h$. In particular $g=\gcd(G,L)$ divides $J_*$. If the two center rises double exactly with lower exponents $r_1,r_2$ and the center fall has lower and upper exponents $R_0,u_0$, the three minors give $D_0=(2R_0-u_0)\gcd(r_1,r_2)$.

The assertion concerns the finite group in the displayed injection. In the presence of free directions it makes no claim that all multiplicative relations modulo $q$ belong to the four-row lattice.
