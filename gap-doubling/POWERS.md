# Odd powers in the entry carrying the large power of 2 or 3

Use the hypotheses and notation of [the main note](README.md) at sufficiently large heights. Write $p$ for the selected changing member of $S=\{2,3\}$, $u$ for the other member and $E$ for the entry containing the selected large power of $p$.

**Proposition.**

* If $p$ is a selected fall at any of the three positions, none of $N-1,N,N+1$ is a perfect power of odd exponent greater than one. This also holds for $n/2$ whenever integral.
* Suppose instead that $p$ rises at $k$. For $t=1,2$ with $m/t$ integral, let $d_0$ be the odd part of the gcd of the exponents in $m/t$. Either $d_0=1$, or $d_0$ is a **single prime** $d\ge101$. In the second case set $U=(m/t)^{1/d}$, $s=k-kt$ and let $P$ denote the selected falling prime at $s$. Then
$$
U-k=u^e P,\qquad
\nu_P(Y_s)=1+\mathbf 1_{P=d},\qquad e=\nu_u(Y_s/t).
$$
If $P\ne d$, at least one of the two retained rises at $s$ has **odd upper exponent**. In particular both cannot double exactly. This uses the conclusion that all six Pell indices are one in this role.

## 1. A local observation

Suppose $U>1$ is an integer with $\log U=y\to\infty$ and $\nu_p(U)\log p>\rho y$ for a fixed $\rho>0$. For $\sigma=\pm1$ the equality $U+\sigma=u^e$ with $e\ge0$ is eventually impossible. Indeed $e>0$ for large $U$, and
$$
\nu_p(U)\le\nu_p(u^{2e}-1)=\nu_p(u^2-1)+\nu_p(e)=O(\log(2+y)),
$$
by lifting, since $e=O(y)$ and $u^2\equiv1\bmod8$ for $p=2$.

Now suppose $\rho>1/2$ and $U+\sigma=u^e P^B$, with $P>3$ prime and $B>0$. Then eventually $B=1$. To check this with varying $U,P,B$, write $e=Bq+b$ with $0\le b<B$, $J=u^qP$. We have $\log J\le(y+O(1))/B$. If $b=0$, lifting on $J^{2B}-1$ gives $\rho y\le 2\log J+\log B$. If $b>0$, apply [Bugeaud–Laurent, Theorem 3 and Corollary 1](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4) in the rational form of [PR 119, LOCAL §5](../gap-indices/LOCAL.md) to $J^{2B}-u^{-2b}$ at $p$. The bases $J,1/u$ are independent $p$-units, with height parameters $\log J,\log 3$ and normalized exponent parameter $O(B)$. This gives
$$
\rho y\ll(1+y/B)(1+\log B)^2.
$$
Since $B=O(y)$, both bounds preclude $B\to\infty$. On a subsequence fix $B,b$ and let $J$ approach a $p$-adic root $\gamma$ of $u^b\gamma^B=\sigma$ by compactness. This is a simple root, so $\nu_p(J-\gamma)=\nu_p(U)+O(1)$. If $B\ge2$, the product for the two real projections and the local forms $X-\gamma Y,Y$ on $(J,1)$ is $O(\exp((1/B-\rho)y))$. The [Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) with any sufficiently small fixed positive exponent contradicts $J\to\infty$. This proves the observation.

## 2. Selected at the square endpoint

Let $E=n$ for a selected fall or $E=m$ for a selected rise at $k$. Take **any** odd divisor $d>1$ of the exponent gcd in $E/t$, $t=1,2$ and $t\mid E$. By [PR 115, ENTRIES](../gap-escape/ENTRIES.md) each of its prime factors is at least 53, and at least 101 in the rise case. Indeed the exception there requires an endpoint switch with the tested entry having valuation one at 2. A selected rise at 2 has large upper valuation, and when 3 is selected the prime 2 is unchanged.

Put $U=(E/t)^{1/d}$, $C=U-k$, $s=k-kt$. The neighbor on the same side is $t(U^d-k)$. The prime outside $S$ selected at $k$ divides $U$ and tends to infinity, so $y=\log U\to\infty$. Also $\nu_p(U)\log p>0.95y$ by the selected power exceeding $M^{0.96}$ and $t\le2$. Thus $p\nmid C$.

For any prime $Q>3$ dividing $C$, lifting gives
$$
Q^{\nu_Q(t(U^d-k))}=Q^{\nu_Q(C)+\nu_Q(d)}\le d C < M^{1/5}
$$
eventually, since $d\ge53$, $d=O(x)$ and $C\le(2M)^{1/d}+1$. In the lower triple every outside-$S$ prime of this neighbor has full power above $M^{1/5}$. Hence $C=u^e$, impossible by §1. This covers $n$ and $n/2$ in the fall case.

In the upper triple the retained rises have full power above $M^{2/5}$, so only the selected fall $P$ can occur outside $S$ in $C$. By §1 it must occur exactly to exponent one. Also $\nu_u(C)=\nu_u(U^d-k)$, since $d$ is coprime to 6 and an odd power acts bijectively on the nonzero residues modulo 2 or 3. If $u\mid C$, the quotient reduces to $d$ modulo $u$ since $k^{d-1}=1$.

Thus **every** such $d$ gives the same $C=u^eP$ determined by the neighbor. Since $U$ is strictly decreasing with $d$, there is at most one nontrivial odd divisor of the exponent gcd. It must be prime. Lifting at $P$ now gives the claimed upper exponent.

When $P\ne d$, all prime divisors of
$$
R=\frac{U^d-k}{U-k}
$$
are the retained rises, with their full upper exponents. Indeed neither $p$ nor $u$ nor $P$ contributes to $R$, and $t$ has no odd factors. If both retained exponents were even then $R$ would be a square. The two pairs $(U,U-k)$ and $(tU^d,t(U^d-k))$ would have the same quadratic field, since the ratio of their products is $t^2 U^{d-1}R$. In the notation of [the index note](INDICES.md), the first pair gives a strictly smaller totally positive unit above one. The second unit is unchanged by removing the common factor $t$, and $U^d>U$. This contradicts [PR 119 §6–7](../gap-indices/README.md), which gives index one for every upper pair when $p$ rises at $k$.

## 3. A selected fall in the consecutive pair

Suppose $E=X_s$ for $s=0$ or $h$. By [PR 120, NEIGHBORS](../gap-classes/NEIGHBORS.md) the other two lower entries already have gcd one outside $S$, covering also $n/2$ when integral. If $E=U^d$ with $d$ an odd prime, take the other shift $s'$ in the pair, $\sigma=s'-s=\pm1$. Again $U\to\infty$ since the retained primes divide it, and $\nu_p(U)\log p>0.46\log U$.

If $d\ge5$, for every prime $Q>3$ in $U+\sigma$ its full power in $X_{s'}$ is at most $d(U+\sigma)=o(M^{0.205})$. This is impossible by [PR 119 §2](../gap-indices/README.md), so $U+\sigma=u^e$, excluded by §1. If $d=3$, the selected fall at $s'$ is too large to occur. Both retained rises cannot occur together, as their product of full powers exceeds $M^{0.41}$ and would divide $U+\sigma$ by lifting at primes above 3. Thus
$$
U+\sigma\ll Z^2 M^{0.306}\le M^{0.326},\qquad U+\sigma\gg M^{0.33},
$$
using the lower remainder bound from PR 119 §2 and $E\ge M/(4Z)$. This is a contradiction.

## 4. A switch when 2 rises at $k$

In the subcase of [PR 119, SWITCH](../gap-indices/SWITCH.md), $p=2$, $\nu_2(n)=1$, $3\nmid g$ and
$$
n=2q^l,\quad m=2^{2A+1}q^v,\quad q-k=2^s3^e,\quad
l>198v,\quad e\ge1,\quad 3^{e-1}\mid A
$$
with $l$ a prime tending to infinity and $v$ odd. Take $t=2$. Then $\gcd(A,v)$ is one or a single prime $d\ge101$. In the latter case the selected fall $P$ at $h$ satisfies
$$
P=(4^{A/d}q^{v/d}-k)/3^e,\qquad
\nu_P(Y_h)=1,\qquad
l\mid (k+3^e)^d-(k+3^e).
$$
Indeed by [PR 117, SWITCH §2](../gap-nine/SWITCH.md) all odd primes other than 3 at $h$ are $1\bmod 2l$, and the exponent of 3 there is $e$. Hence $P>d$ since $d\mid v$. Reducing $U-k$ and $U^d-k$ modulo $l$ gives the divisibility. Since $k+3^e\ge2$, the integer on its right is positive and $ed$ must tend to infinity. In this case the two retained upper exponents at $h$ cannot both be even.
