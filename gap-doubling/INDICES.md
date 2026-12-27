# No fixed odd Pell index above one

Use the hypotheses and notation of [the main note](README.md), at sufficiently large heights. Write $S=\{2,3\}$. An integral $S$-unit is a nonzero integer supported on these primes, allowing a sign.

For a pair $A,A+t$ in one triple, $t=1,2$, take the index of the totally positive unit
$$
\theta=\frac{2A+t+2\sqrt{A(A+t)}}t
$$
relative to the least totally positive unit above one in the full quadratic integer ring at this embedding.

**Proposition.** Given any fixed $B$, eventually each upper index belongs to $\{1,2\}$ or is a prime greater than $B$. In the index-two case $k=-1$ with $M+1$ a square, both $M$ and $m=M-1$ have gcd of outside-$S$ exponents one. The lower indices are eventually one by [PR 119](../gap-indices/README.md).

## 1. Two inputs

**Superelliptic lemma.** Let $f$ be a fixed integer polynomial with at least two distinct roots of the same multiplicity $e\in\{1,2\}$. In
$$
f(T)=b y^a
$$
with $T,y$ integers, $y$ nonzero and not an $S$-unit, $b$ any integral $S$-unit, and $a/\gcd(a,e)\ge3$, the integers $T$ are bounded.

Indeed take $K=\mathbb Q$ and include the infinite place with 2 and 3. Apply [Bérczes, Bugeaud, Győry, Mello, Ostafe and Sha, Theorems 2.2 and 2.1(ii)](https://arxiv.org/pdf/2310.09704#page=4). Theorem 2.2 bounds $a$ uniformly, since the $S$-norm of $b$ is one, even when its height varies. For each of these finitely many $a$, two reduced exponents coincide at $a/\gcd(a,e)\ge3$. Thus the LeVeque condition and the gcd condition of Theorem 2.1(ii) hold, bounding $h(T)$ uniformly in $b$.

**Index input.** By [PR 119 §§3–7](../gap-indices/README.md), only a single odd prime $\ell\ge101$ can occur as an odd upper index above one. The selected rise at $k$ of the small prime $p\in S$ already forces all indices to be one. Suppose there is an unbounded sequence with fixed $\ell$, fixing also the pair, the prime and its role. Define
$$
V_0=2,\quad V_1=T,\quad V_{a+1}=T V_a-V_{a-1},\qquad
B_\ell(T)=1+\sum_{a=1}^{(\ell-1)/2} V_a(T).
$$
For the trace $T\ge3$ of the $\ell$-th root of $\theta$, we have
$$
4A=t(V_\ell(T)-2)=t(T-2)B_\ell(T)^2,\quad
4(A+t)=t(V_\ell(T)+2)=t(T+2)B_\ell(-T)^2. \tag{1}
$$
In particular $T\to\infty$ and $\log T=x/\ell+O_\ell(1)$. The roots of $B_\ell$ are simple, being the distinct $\zeta+\zeta^{-1}$ for nonidentity $\ell$-th roots of unity modulo inversion, as follows from the geometric sum. Also $B_\ell(2)=\ell$ and $B_\ell(\pm T)$ is prime to 6 by PR 119 §3.

Each short factor $T\pm2$ avoids the marked primes of its entry, namely both retained rises away from $k$, or the selected rise at $k$. Each marked prime has even upper exponent by (1).

## 2. The small prime falls at $k$

Here $m=b q^a$ with $b$ an integral $S$-unit, $q>3$ the selected rise and $a>100$ eventually, as in [§5 of the main note](README.md). When the pair contains $m$, (1) expresses $4m$ as a fixed polynomial in $T$ with at least two roots of multiplicity two. When the pair omits $m$, we have $4m=V_\ell(T)\pm6$. This polynomial has only simple roots. Indeed $V_\ell(z+z^{-1})=z^\ell+z^{-\ell}$, and a critical point with $z\ne\pm1$ has $z^{2\ell}=1$ and critical value $\pm2$. The values at $z=\pm1$ are also $\pm2$. In either case apply the superelliptic lemma with coefficient $4b$. This contradicts $T\to\infty$.

## 3. The small prime falls in the consecutive pair and the upper pair contains $m$

Write $P,Q$ for the selected fall and rise respectively at $k$. Both lie outside $S$ and tend to infinity. They are the only primes of $m$ outside $S$. The exponent of $Q$ is even by (1). By [PR 120, NEIGHBORS](../gap-classes/NEIGHBORS.md), $\nu_P(m)$ is odd, using $m/n$ square and the gcd-one conclusion for $n$.

Therefore $P$ divides the short factor $T\pm2$ for $m$ in (1). It cannot divide the corresponding $B_\ell(\mp T)$, since their common primes divide $\ell$ and eventually $P>\ell$. The latter factor is prime to 6, so
$$
|B_\ell(\mp T)|=Q^{\nu_Q(m)/2}.
$$
Here $\nu_Q(m)\log Q>0.96x$ while $Q\le2\sqrt Z$, so the exponent exceeds 50. The superelliptic lemma, with coefficient $\pm1$, again contradicts $T\to\infty$.

## 4. The small prime falls in the consecutive pair and the upper pair omits $m$

Let the small prime fall at $s\in\{0,h\}$, write $s'$ for the other member and put $\delta=s-s'=\pm1$. Let $U=T\pm2$ be the short factor for $Y_s$. This is an integral $S$-unit. Indeed it avoids the retained rises and the only remaining primes of this entry are in $S$. By (1),
$$
4Y_{s'}=f(U)
$$
for a fixed monic polynomial of degree $\ell$ since $t=1$.

Set $V=X_s^2/Y_s$ and let $G$ be the part of $g_{s'}$ outside $S$. We have
$$
\log G\ge0.485x-O(1),\qquad G\mid f(U),\qquad V\equiv\delta\pmod G.
$$
Indeed $g_{s'}\ge\sqrt{M/(2Z)}$, and the removed part divides $c_{s'}\le Z$ since the changing member of $S$ is absent at the adjacent shift $s'$. The congruence uses $X_s\equiv Y_s\equiv\delta\bmod G$.

The denominator of $V$ is $F_s\le Z$. Its numerator is $c_s(X_s/g_s)^2$ with part outside $S$ at most $c_s\le Z$, since all falls here are in $S$. Also $M^{0.98}\ll V\ll M$. Thus for normalized absolute values,
$$
\sum_{v=\infty,2,3}\log|V|_v\le0.01x,\qquad
\sum_{v=2,3}\log^+ |V|_v^{-1}\le1.01x+O(1).
$$
The second bound uses the whole numerator. For $U$ the corresponding sums are zero and $\log U\le x/\ell+O_\ell(1)$.

Use the $110\ell$ monomials $U^a V^b$, $0\le a<10\ell,\ 0\le b\le10$. The subspace of polynomials $P$ with $f(U)\mid P(U,\delta)$ has codimension $\ell$ by polynomial division. An integral basis over the rationals is
$$
U^a f(U)\quad(0\le a<9\ell),\qquad
U^a V^b(V-\delta)\quad(0\le a<10\ell,\ 0\le b<10).
$$
Independence follows by evaluating at $V=\delta$ and then dividing the remainder by $V-\delta$. Evaluate these $109\ell$ functions and multiply by $F_s^{10}/G$. The resulting coordinates are integers by the divisibilities above. Their sup norm is $O_\ell(M^{20.1})$.

At each of the three places, put the original monomials in decreasing order of local magnitude, breaking ties in a fixed order. Row-reduce the basis in those columns. These are invertible rational changes of basis from a finite list, as $\ell$ is fixed. Before common scaling each output is bounded locally by a constant times its pivot monomial, since all earlier columns vanish in that row. At different places the pivots may differ.

For the product of all monomials over the three places the log is at most $5.5\ell x$ by summing $b$. Dropping the $\ell$ nonpivots per place adds at most
$$
\ell\left(10\ell\log U+10(1.01x+O(1))\right)\le20.1\ell x+O_\ell(1).
$$
There is no loss at infinity for large heights. Since $G$ is prime to 6, scaling adds at most $109\ell(0.10-0.485)x+O_\ell(1)$. The combined log is at most
$$
-16.365\ell x+O_\ell(1).
$$
This suffices for exponent one in the [Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2). A proper subspace yields a fixed nonzero polynomial relation in $U,V$. Since $m$ is a nonconstant polynomial in $U$, and $V$ is a nonconstant rational function of $n$ over the field of $U$, the two functions are formally independent. Substitute for $V$, take the norm over $U$ and clear denominators to get a fixed nonzero polynomial in $n,m$. [PR 120 §3](../gap-classes/README.md) rules out an unbounded sequence on such a curve. This completes the exclusion of fixed odd indices.

## 5. Index two

By PR 119 §7 this requires $k=-1$ and $M+1=B^2$. Both $M=B^2-1$ and $m=B^2-2$ have a prime outside $S$ with odd exponent. For $M$ use the rank-two conclusion in [PR 120 §2](../gap-classes/README.md) at the center, and for $m$ use the same section or the neighbor theorem at $n$. If the gcd of their respective outside-$S$ exponents exceeds one for either entry, it is odd and at least three. Apply the superelliptic lemma to the corresponding polynomial $B^2-1$ or $B^2-2$, taking that gcd as the exponent. This bounds $B$, proving the last claim.
