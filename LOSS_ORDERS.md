# Common divisors and growth at both endpoints of the loss equation

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Partial result for review

This note continues [PR 25](https://github.com/mateocebrian2-afk/erdos-850-research/blob/744d2f1ebfd91bbb24961d2ba3b279599e08affb/TWO_ODD_POWERS.md). The arguments use matching prime supports at the endpoints. They do not address the center equation in isolation.

Suppose $x<y$ are positive starts with the same prime divisors at each corresponding position, $x\mid y$, $x+2\mid y+2$, and $K=(y-x)/\operatorname{lcm}(x,x+2)$ is odd with exactly two distinct prime factors. Consider the loss case $x+1\nmid y+1$. Label the two odd primes as in PR 25, so that
$$
K=p^a q^b,\quad Q=q^r,\quad Z=p^t,\quad
m=x+1=KQ,\quad n=y+1=KZ,\qquad 2Z=m^2+2Q-1. \tag{1}
$$
All four exponents are positive. Put
$$
g_p=\gcd(a,t),\quad g_q=\gcd(b,r),\quad
h=\gcd(t/g_p,r/g_q),\qquad U=p^{g_p h},\quad V=q^{g_q h}.
$$

**Proposed conclusions.** Each endpoint has an odd prime whose exponent in the upper entry exceeds three times its lower exponent. At one of the endpoints the factor exceeds five. In the center the factor at $p$ exceeds seven. These statements have no computational input. The computations below give
$$
U,V>10^{12},\qquad m>10^{100}.
$$
The height bound on $m$ uses only the analytic reductions of PR 25 and the new exponent obstruction in Section 3. In the case $a=b=1,r=2$ the combined results give $m>10^{1182}$. This leaves the general loss case open.

## 1. An exact common divisor

Write $\nu=v_2$, $\sigma=\pm1$ with $m\equiv\sigma\bmod4$, and $w=\nu(m-\sigma)$. From Sections 1–2 of PR 25 we use
$$
s=\nu(t)-\nu(a)=\nu(r)-\nu(b)\ge1,\qquad
c=\nu(Z-1)=\nu(Q-1)=\nu(K-\sigma),\qquad w\ge c+1.
$$
Here $c\ge4$, $p\equiv1,7\bmod8$ and $q\equiv1,3\bmod8$. Indeed (4)–(5) there give $c=v_2(p-\epsilon_p)+v_2(a)+s$ where $\epsilon_p$ is the sign of $p$ modulo 4. In particular $Z,Q$ are squares.

Let $a'=a/g_p,\ t'=t/g_p,\ b'=b/g_q,\ r'=r/g_q$. Both $a',b'$ are odd and $\nu(t')=\nu(r')=s$. Consequently $h$ is even and $Z=U^i,Q=V^j$ with $i=t'/h,j=r'/h$ both odd. Thus $c=\nu(U-1)=\nu(V-1)$.

For the quotients
$$
C=\frac{n-1}{m-1}=1+K(m+1)/2,\qquad E=\frac{n+1}{m+1}=1+K(m-1)/2
$$
we claim
$$
\boxed{D:=\gcd(CE,m^2-1)=\gcd(CE,K^2-1)=\gcd(Z+1,Q+1)=\gcd(U+1,V+1)}. \tag{2}
$$
In particular $\operatorname{rad}(CE)=\operatorname{rad}(D)$ by support equality. Here $\operatorname{rad}$ multiplies the distinct prime divisors.

The quotients are coprime since their difference is $K$ and both are 1 modulo $K$. At an odd prime dividing $C$, support equality gives $m\equiv n\equiv1$ and hence $K\equiv-1$ modulo the prime. For $E$ the signs reverse. At any odd prime power dividing $CE$, the condition $m^2\equiv1$ is therefore equivalent to $K^2\equiv1$. Indeed the signs lift uniquely if the squares are 1, and each signed equality implies the other by the formula for the vanishing quotient. In this case $n\equiv m$ and $K\equiv-m$, so $Z\equiv Q\equiv-1$. Conversely, if $Z\equiv Q\equiv-1$ at an odd prime power, (1) gives $m^2\equiv1$ and $K\equiv-m$. Substitution gives $C\equiv0$ if $m\equiv1$ and $E\equiv0$ otherwise.

At such a prime power raise $K$ to $r'$. Since $r'$ is even and $b'$ odd,
$$
(p^{g_p})^{a'r'}\equiv -1,\qquad (p^{g_p})^{t'}\equiv-1.
$$
The gcd of the exponents is $h$ since $\gcd(a',t')=1$. Both exponents divided by $h$ are odd. Bézout coefficients for two odd coprime integers have odd sum, so $U\equiv-1$. Using $K^{t'}$ gives $V\equiv-1$. The converse follows by taking odd powers.

Finally, write the odd and even quotients in this order.
$$
X=1+K(m-\sigma)/2,\qquad Y=1+K(m+\sigma)/2,\qquad k=Y-X=\sigma K.
$$
We have $X\equiv1$ and $Y\equiv2$ modulo $2^c$ by $w\ge c+1$ and $\sigma K\equiv1\bmod2^c$. All four gcds in (2) have 2-adic valuation one. This proves (2).

## 2. Simultaneous growth, without a size restriction

For each sign let $A_\pm$ be the maximum of $v_\ell(n\pm1)/v_\ell(m\pm1)$ over odd primes dividing $m\pm1$. Both sets are nonempty because $X,Y>2$ and $\nu(Y)=1$. Set
$$
L=\max\{j+1,(i+1)/2\}.
$$
Then
$$
\boxed{\frac1{A_--1}+\frac1{A_+-1}<\frac1L.} \tag{3}
$$

To see this put $R=D/2$ and let $R_-,R_+$ be the odd parts of $\gcd(C,m-1),\gcd(E,m+1)$ respectively. By (2) and the matching supports $R=R_-R_+$. We have $K^2>2^{c+1}R$ because $\nu(K^2-1)=c+1$. Also $U,V\ge 2R-1>R$. Hence
$$
K^2Q>2^{c+1}R^{j+1},\qquad
K^2Q=K m>K\sqrt{Z}>2^{(c+1)/2}R^{(i+1)/2}.
$$
The inequality $m^2>Z$ follows from (1). The odd parts of $C,E$ are each at least $(K^2Q-K+2)/4>K^2Q/5$ since $m>5$. As $c\ge4$, both odd parts exceed $R^L$.

At one endpoint put $e$ equal to the valuation of its quotient at an odd prime in that quotient and $d$ equal to the lower valuation. The contribution to $R_\pm$ has exponent $\min(e,d)$. Thus $e\le\max(1,A_\pm-1)\min(e,d)$. Multiplication over the primes gives
$$
R^L<R_\pm^{\max(1,A_\pm-1)}.
$$
Each maximum must exceed $L\ge2$. Taking logarithms and adding the two bounds on $\log R_\pm$ gives (3). In particular both $A_\pm>3$ and at least one exceeds 5. If $j\ge3$ both exceed 5 and one exceeds 9.

For the center, $P=p^a$ satisfies $P^2\mid 2Q-1$ by (1) and $t>2a$. Thus $Z>m^2/2=P^2q^{2b}Q^2/2>P^6$ since $q^{2b}\ge9$. This proves $t>6a$ and $v_p(n)/v_p(m)>7$.

## 3. Two witnesses in a single exponent expression

Put $A=p^{g_p}, B=q^{g_q}$. The following integer depends only on the reduced exponents.
$$
\boxed{W=hij+a'j+3b'i=\frac{t'r'+a'r'+3b't'}h.}
$$
There must be **two distinct odd prime factors** $\ell$ of $W$, one from each endpoint, satisfying
$$
\ell\nmid ij,\qquad \ell\equiv1\pmod{2^{1+v_2(h)}},\qquad A^h\equiv B^h\equiv-1\pmod\ell.
$$
In fact, if $d$ is the lower valuation at the selected prime, then $\ell^d\mid W$.

**Proof.** By (3), for each $\epsilon\in\{1,-1\}$ choose an odd prime $\ell$ with
$$
d=v_\ell(m-\epsilon)>0,\qquad v_\ell(n-\epsilon)>3d.
$$
The two primes are distinct since the endpoints differ by 2. Write $u=\epsilon m-1$. The corresponding quotient $1+K(m+\epsilon)/2$ vanishes modulo $\ell^{2d}$, so
$$
K\equiv-\epsilon(1-u/2),\quad n\equiv\epsilon,\quad
Z\equiv-(1+u/2),\quad Q\equiv-(1+3u/2)\pmod{\ell^{2d}}.
$$
Here $u^2$ vanishes at this precision. Since $K^{hij}=Z^{a'j}Q^{b'i}$, expanding both sides gives $Wu/2\equiv0\bmod\ell^{2d}$. This proves the claimed divisibility.

By (2), $U=A^h,V=B^h$ are both $-1$ modulo $\ell^d$ because $v_\ell(m^2-1)=d$ and the quotient valuation exceeds $2d$. Thus the order of $A$ modulo $\ell$ divides $2h$ but does not divide $h$, proving the residue restriction. In particular $\ell\ne3$. Both $Z+1$ and $Q+1$ have valuation exactly $d$ by the expansions above. If $\ell\mid i$, the factor $(U^i+1)/(U+1)$ vanishes modulo $\ell$ by the alternating sum formula, a contradiction. Likewise $\ell\nmid j$.

For example, $W$ is even and must be at least $2\cdot5\cdot13=130$. If $4\mid h$, the two smallest possible primes are 17 and 41, giving $W\ge1394$. This obstruction applies for arbitrarily large prime bases.

## 4. Excluding all centers through $10^{100}$

This search uses Sections 1–3 only. In particular it uses neither the finite tests of PR 25 nor the order search below. Suppose $m\le H=10^{100}$, write $T=t'=hi$, $R_0=r'=hj$, $v=b'+R_0$. Then
$$
m=A^{a'} B^v,\qquad 2A^T=A^{2a'}B^{2v}+2B^{R_0}-1.
$$
Here $A\ge7$ by $p\equiv1,7\bmod8$, and $B\ge3$. Both are odd. Since $m$ is odd, $m<H$. As $Z<m^2$, we have
$$
7^T<H^2,\quad 7^{a'}3^v<H,\quad T>6a',\quad
\gcd(T,a')=\gcd(R_0,b')=\gcd(i,j)=1.
$$
Thus $T<238$ and $v<210$. Enumerate every even $h$ and positive odd $i,j,a',b'$ under these constraints. Require at least two distinct prime divisors of $W$ meeting the residue and coprimality conditions of Section 3.

For each remaining tuple enumerate just the base attached to the larger of $T/2,v$ (choose $A$ in a tie). Indeed $A^{T/2}<H$ and $B^v<H$. Allow all odd integers, including those which are not prime powers. For the selected base $u$, at least two eligible primes must divide $u^h+1$.

It remains to recover the other base. The [first implementation](loss_exponents.py) uses binary search. With $A$ fixed, the right side increases strictly in $B$. With $B$ fixed, the expression $A^{2a'}(2A^{T-2a'}-B^{2v})$ is nonpositive until the bracket becomes positive and then increases strictly. The target $2B^{R_0}-1$ is positive. We test equality at the first crossing, using upper bounds rounded up to powers of two.

The [second implementation](audit_loss_exponents.py) loops directly over $T,R_0$ and obtains $h$ by taking their gcd. It uses integer roots. For $s_0=T/2-a'$,
$$
0<\sqrt2 A^{s_0}-B^v=
\frac{2B^{R_0}-1}{A^{2a'}(\sqrt2 A^{s_0}+B^v)}<1.
$$
Thus $B^v=\lfloor\sqrt2 A^{s_0}\rfloor$ and $A^{s_0}=\lfloor B^v/\sqrt2\rfloor+1$. Test the required perfect power and substitute back into (1).

| Quantity | Both programs |
|---|---:|
| Reduced exponent tuples after the $W$ test | 112,145 |
| Smallest $\max(T/2,v)$ | 15 |
| Odd base trials | 5,249,625 |
| Other base reconstructions attempted | 164,284 |
| Equalities | 0 |

This proves the proposed bound $m>10^{100}$. With the separate $K>10^8$ test in PR 25 it implies $n=KZ>K m^2/2>5\cdot10^{207}$. The searches do not put a cap on $n$ as a hypothesis.

## 5. Recovering two squares from the quotients

The following identities recover both terms of the equation.
$$
X+Y-2=k^2 Q,\qquad 2XY-X-Y=k^2 Z. \tag{4}
$$
Indeed $X+Y-2=Km$, and expansion of the second expression gives $Km+K^2(m^2-1)/2=Kn$. Both right sides are squares. In particular $\sigma m=(X+Y-2)/k$ and $\sigma n=X(\sigma m+1)-1$.

We have
$$
X\equiv1,\quad Y\equiv2\pmod{2^c},\qquad
X+Y\equiv3+2^c\pmod{2^{c+1}}. \tag{5}
$$
The sum follows from (4) and $K^2\equiv1\bmod 2^{c+1}$. These congruences allow cancellation in $Y-2$.

Also $X$ cannot be a square. Otherwise the center quotient $Z/Q$ and its adjacent quotient $X$ would both be rational squares, contradicting [the pairwise square-class separation](PAIRWISE_SUPPORT_RANK.md) from Størmer's theorem. At any prime of one quotient the other is 1 by the formulas and matching supports.

## 6. Searching one power at a time

Fix **either** $z=U$ or $z=V$, written $z=B^e$ with $B$ prime and $e$ positive even. The corresponding known quantity $Z$ or $Q$ is $z^{2f+1}$ for one nonnegative integer $f$. There is no bound on $f$ or on the other prime. Enumerate every such $z\le10^{12}$ in the indicated residue classes for $B$, requiring $c=\nu(z-1)\ge4$. Each odd prime of $z+1$ has five options. It may be unused, or occur in one of $X,Y$ with either odd or positive even exponent. Use (2) and coprimality. Require an odd exponent in $X$ and at least one odd prime in $Y$.

In both programs the modulus $M$ describes **exponents**. Start with parity, and lift each exponent class modulo $M$ to every class modulo the next entry of
$$
2,\ 4,\ 12,\ 36,\ 72,\ 360,\ 720,\ 1440,\ 4320.
$$
A zero residue can represent a positive multiple of $M$. The factor 2 in $Y$ is fixed. The following necessary tests apply.

* At $B$ both quotients equal 1 modulo $B$. At any assigned odd prime the opposite quotient equals 1. For a representative $x_0$ of a tested quotient, its other possible values differ by products of $M$-th powers of its assigned primes. If $d$ is the lcm of their orders **after** raising to $M$, require $x_0^d=1$ there. At parity the quadratic residue test suffices as an initial filter.
* For (5), residues are known modulo $2^{\nu(M)+2}$ because every odd $M$-th power is 1 modulo this modulus. Use the first two congruences to the available precision, and the sum once the full precision is available.
* At an odd auxiliary prime $\ell$ outside both supports and distinct from $B$, use the first stage $M\ge4$ with $\ell-1\mid M$. This includes 3 at stage 4. The quotient residues are now fixed. If $k\ne0\bmod\ell$, recover $Q,Z$ from (4). The unknown side must be a nonzero square. The known side must be $z(z^2)^f$.
* If $k\equiv0\bmod\ell$, the prime must be the other center prime, so at most one auxiliary prime can do this. Check its residue class modulo 8 and require $X=Y=1\bmod\ell$. In the $U$ search it is $q$, so $Z\equiv-1/2$. In the $V$ search it is $p$, so $Q\equiv1/2$. These follow from (1).
* In either case the known side fixes $f$ modulo the order of $z^2$ at $\ell$ or is impossible. Retain the same $f$ throughout. Two classes must agree modulo the gcd of their periods. One implementation merges them successively and the other checks all pairs.

Every actual integer solution would supply a branch of this finite search at each level. It is enough for all branches to terminate. The tests need not reconstruct any of the unbounded exponents.

| Quantity | $U$ | $V$ |
|---|---:|---:|
| Powers before the $c$ test | 39,319 | 39,311 |
| With $c\ge4$ and at least two odd primes in $z+1$ | 35,766 | 17,897 |
| Entering $M=4$ | 226,142 | 114,273 |
| Entering $M=12$ | 8,314 | 790 |
| Entering $M=36$ | 7,344 | 609 |
| Entering $M=72$ | 3,721 | 352 |
| Entering $M=360$ | 370 | 2 |
| Surviving | 0 | 0 |

Counts at a stage refer to incoming branches, each of which can produce several children. The Python check uses a different assignment order, tests modulo 8 earlier, reconstructs the signed centers and checks all pairs of periods. The C++ program uses (4) and merges periods. The logs agree on every tabulated count. This gives $U,V>10^{12}$ independently of the height search.

**A consequence for $a=b=1,r=2$.** Here $h=2,j=1$ and $W=5i+1$. The first positive odd $i$ for which $5i+1$ has two distinct prime factors congruent to 1 modulo 4 is 197, with $986=2\cdot17\cdot29$. This small check is included below. Since $p^2=U>10^{12}$ and $m^2>Z=p^{2i}$, we obtain $m>10^{1182}$ in this subcase.

## 7. Reproduction and limits

Use GCC with 128-bit integer support and Python 3.9 or later with SymPy. Keep assertions enabled. Both height implementations use arbitrary-precision integers. The C++ order search uses 128-bit intermediates for modular products, with moduli at most $10^{12}+1$ and order times stage at most $4320\cdot10^{12}$.

~~~sh
python3 loss_exponents.py > /tmp/loss_exponents.log
diff -u loss_exponents.log /tmp/loss_exponents.log
python3 audit_loss_exponents.py > /tmp/audit_loss_exponents.log
diff -u audit_loss_exponents.log /tmp/audit_loss_exponents.log
g++ -std=c++17 -O3 -Wall -Wextra loss_orders.cpp -o /tmp/loss_orders
/tmp/loss_orders > /tmp/loss_orders.log
diff -u loss_orders.log /tmp/loss_orders.log
python3 audit_loss_orders.py > /tmp/audit_loss_orders.log
diff -u audit_loss_orders.log /tmp/audit_loss_orders.log
python3 -c 'from loss_exponents import factors; print(next(i for i in range(1,199,2) if sum(l%4==1 for l in factors(5*i+1))>=2))'
~~~

[Height](loss_exponents.log) · [height audit](audit_loss_exponents.log) · [orders](loss_orders.cpp) · [log](loss_orders.log) · [alternative search](audit_loss_orders.py) · [log](audit_loss_orders.log).

The two implementations of each calculation share the same mathematical reductions. External review is pending. The exponent obstruction does not bound $W$ above. The unresolved loss case requires large reduced powers and two distinct witness primes dividing $W$ with opposite signs of $K$. Other multipliers and other divisibility patterns also remain outside the scope of this argument.
