# Higher multiplicities in the three shifted power ratios

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Computer-assisted argument for review

For positive integers $x<y$ set $m=x+1$, $n=y+1$, $s=m^2$ and $X_i=m+i$, $Y_i=n+i$ for $i=-1,0,1$. Use

$$
t=\frac{n-m}{m^3-m}=\frac ab \quad (\gcd(a,b)=1),\qquad
N_k=\operatorname{lcm}_{i=-1,0,1}\frac{Y_i}{\gcd(Y_i,X_i^k)}.
$$

**Proposed inequalities.** Without any prime support assumption,

$$
\boxed{m^2\le 2^{177302}b^{36}N_{15}^6,\qquad
m^2\le 2^{1514297137}b^{4368}N_{24}^{882}.}
$$

In particular, bounded $b$ and bounded $N_{24}$ allow only finitely many pairs, since $n\le N_{24}m^{24}$. The condition $N_k=1$ means that $v_p(Y_i)\le k v_p(X_i)$ for every prime and every position. Three divisibilities $X_i\mid Y_i$ imply $b\le2$ by taking the lcm. Section 5 gives a power saving for the number of possible starts under a restriction on $N_k$, **without bounding $b$**.

The constants are far beyond direct search. The [degree 13 result](DEGREE_13.md) still gives a much more useful exclusion for $b=1$. The argument below cannot yet force a factor above 24 for all matches. It does not resolve #850.

## 1. The small gap case

Fix $k=15$ or $24$ and write $N=N_k$. If $t<1$, put $g=\gcd(m,n)$, $u=n/g$, $v=m/g$. Then $v\mid b$ and

$$
(b/v)u=as+b-a,\qquad \gcd(u,g^2)\mid b-a.
$$

Since $\gcd(u,v)=1$, the central denominator is $u/\gcd(u,g^{k-1})$. Consequently

$$
a(s-1)/b < u \le N |b-a|^{\lceil(k-1)/2\rceil}.
$$

Thus $s\le 2Nb^{13}$, which suffices. Henceforth $t\ge1$.

## 2. Integrality from higher multiplicities

Write $D_i=(m^3-m)/X_i$, so $D_0=s-1$, $D_1=s-m$, $D_{-1}=s+m$. Put

$$
A_i=b+aD_i=bY_i/X_i,\qquad
P=\prod_i(1+tD_i)=\frac{\prod_i A_i}{b^3}
\ge (st)^3(1-1/s)^2\ge (st)^3/2 .
$$

Since $Y_i\mid N X_i^k$, we have $A_i\mid bN X_i^{k-1}$.

Take a positive integer $d$, an integral polynomial $F(s,t)$ of bidegree at most $(I,J)$ with $J\ge d$, and its reversal $F^*(s,r)=r^JF(s,1/r)$. Impose the following linear conditions for $0\le h<d$ at all three positions in $\mathbb Z[m]$,

$$
(m+i)^{(k-1)(d-h)}\ \mid\ [U^h]F^*(m^2,-D_i+U). \tag{1}
$$

Set $G=b^JF(s,t)=a^JF^*(s,b/a)\in\mathbb Z$. Substitute $U=A_i/a$. For $h<d$, the coefficient supplies $X_i^{(k-1)(d-h)}$, while the substituted power supplies $A_i^h$ after clearing denominators. For $h\ge d$ that power suffices by itself. Hence

$$
A_i^d\mid (bN)^dG \quad\text{for each }i. \tag{2}
$$

We claim the stronger joint statement

$$
\boxed{2^{(k+1)d} b^{J-d} N^d \frac{F(s,t)}{P^d}\in\mathbb Z.} \tag{3}
$$

Here is the detail that saves powers of $b$. Assume $G\ne0$ and fix a prime $p$. Write $\nu=v_p$, $\lambda=\nu(2)$, $e=\nu(b)$, $h_0=\nu(n-m)$, $\xi_i=\nu(X_i)$ and $\eta_i=\nu(Y_i)$. Thus $e=\max(0,\sum_i\xi_i-h_0)$.

* If $\max_i\xi_i\le h_0$, then $e\le\lambda$ because only the endpoints can share a prime and their gcd divides 2. Adjacent $A_i$ have gcd dividing $b$, and the endpoint gcd divides $2b$. Indeed a common divisor is coprime to $a$ and divides the difference of the two $D_i$, which is up to sign $m-1$, $m+1$ or $2m$ respectively. The corresponding adjacent $D_i$ are multiples of that difference, while both endpoint $D_i$ are multiples of $m$. Choose an $A_i$ of highest valuation. By (2) its valuation is at most $e+\nu(N)+\nu(G)/d$. The other two together contribute at most $2e+\lambda$. Subtracting $3e$ gives $\nu(P)\le \nu(N)+\nu(G)/d+\lambda$.
* Otherwise take $i$ with $\xi_i>h_0$ maximal. Then $\eta_i=h_0$, and each of the other two $\xi_j$ is at most $\lambda$. Thus $\eta_j\le k\lambda+\nu(N)$ for those two, and their minimum is at most $\lambda$ since their entries differ by at most 2. As $\sum_i\xi_i=h_0+e$, we obtain $\nu(P)\le \nu(N)+(k+1)\lambda-e$.

In both cases $d\nu(P)\le \nu(G)+d(\nu(N)+(k+1)\lambda-e)$, proving (3). For $G=0$ it is automatic.

## 3. The finite certificates

Write $t=s^\alpha$ with $\alpha\ge0$. The [driver](interpolation.py) lists the right endpoints and multiplicities of consecutive intervals from 0 to 1, then takes reciprocal intervals as well. Infinity is written $1/0$. For each interval use the monomials $s^i t^j$ with $0\le i,j<15d$ satisfying, at **both** endpoints $a'/b'$,

$$
b'(i-3d)+a'(j-3d)<0.
$$

Here $I,J$ are the respective maximum exponents and $C$ is the number of monomials. With $q$ the larger endpoint denominator, integrality at the two endpoints and linearity in $\alpha$ give

$$
s^it^j/(st)^{3d}\le s^{-1/q}.
$$

At infinity the test means $j<3d$, so the exponent decreases along the last ray.

Reflection in $m$ exchanges the endpoints in (1). For each $0\le h<d$ put $w=(k-1)(d-h)$ and $z=J-j-h$. In the column for $(i,j)$, use zero if $z<0$. Otherwise use the following entries multiplied by $\binom{J-j}{h}$,

* at the center, $[s^\ell]s^i(1-s)^z$ for $0\le\ell<\lceil w/2\rceil$,
* at $u=m+1$, $[u^\ell](1-u)^{2i}[-(1-u)(2-u)]^z$ for $0\le\ell<w$.

These give precisely (1), with $R=\sum_h(w+\lceil w/2\rceil)$ rows. Every entry has absolute value at most $2^{2I+4J}$ by the sum of absolute coefficients, since $6^J 2^J\le 2^{4J}$.

For every interval the [checker](interpolation.cpp) verifies the following statements modulo 1009.

1. The matrix has full row rank $R<C$.
2. On setting $s=7$, polynomials from a kernel basis have maximum degree $J$ in $t$ and joint gcd of degree zero. The test stops as soon as both properties hold for a subset.

A second run uses 1013 and $s=11$, reversed column order and a different block width. Its rows come from the Taylor expansion of $F(s,-1/D_i+U)$ multiplied at order $h$ by $(-D_i)^{J-h}$. This replaces the binomial factor by $\binom{j}{h}$ and $z$ by $J-j$, with an endpoint recurrence instead of convolution. Inversion and multiplication by a unit give an invertible triangular change in Taylor coefficients in the local rings at the two positions, since $D_0(0)=-1$ and $D_1(-1)=2$. Lower orders require at least as much vanishing as higher ones. Thus the vanishing conditions agree over both fields and over the rationals. The two passes share the elimination code. The largest matrix is $7975$ by $7979$.

## 4. Why these checks suffice

Lift the first pass's pivot columns over the integers. For each free column, set that free coordinate to the pivot determinant and the other free coordinates to zero. Cramer's rule gives an integral kernel vector reducing to the corresponding modular basis vector times the same nonzero determinant. Its coefficients are bounded by $H=R!\,2^{(2I+4J)R}$, and the sum of their absolute values is at most $CH$.

One must rule out *simultaneous* vanishing at the actual $(s,t)$. Take all lifted $t^u F$ for $0\le u<J$, as coefficient rows in degrees $0,\ldots,2J-1$ of $t$. Modulo 1009 at $s=7$ they span that whole space. Indeed, take one specialized polynomial $f$ of degree $J$. The others generate the unit ideal modulo $f$ by the gcd check. Any target of degree below $2J$ is therefore a combination modulo $f$ with multipliers of degree below $J$ by reducing the multipliers. The difference is a multiple of $f$ with quotient of degree below $J$.

Some $2J$-row determinant is consequently a nonzero polynomial in $s$ over the integers with coefficient norm at most $(2J)!(CH)^{2J}$, using the sum of absolute coefficients. If every lifted $F$ vanished at $(s,t)$, the vector $(1,t,\ldots,t^{2J-1})$ would force that determinant to vanish at $s$. A positive integer root is at most the norm, by removing any initial power of $s$ and using divisibility of the resulting constant term.

Otherwise (3) and the monomial estimate give

$$
1\le 2^{(k+2)d} b^{J-d} N^d CH s^{-1/q}.
$$

Let $\ell(z)$ be the binary length of a positive integer and $E=\ell(C)+\ell(R!)+(2I+4J)R$. Both cases are covered by

$$
s\le 2^{\max(\ell((2J)!)+2JE,\ q((k+2)d+E))}
 b^{q(J-d)} N^{qd}.
$$

Taking componentwise maxima in the [log](interpolation.log) proves the stated inequalities, including the small gap case.

## 5. Counting starts even when the denominator varies

For $k=15,24$ write $(A,B)=(36,6),(4368,882)$ respectively. Fix $0\le\theta<2/B$. Count starts up to $X$ that have some #850 partner, ordering each pair as $x<y$ to define $N_k$. Require only $N_k\le (x+1)^\theta$. For any

$$
0<\delta<\gamma=\frac{2-B\theta}{A}
$$

the count is $O_{\theta,\delta}(X^{1-\delta})$. In particular $N_k=1$ allows any saving below $1/18$ for 15 and $1/2184$ for 24. This concerns a restricted class of matches, unlike the [unrestricted density argument](SPLIT_DENSITY.md).

**Proof for smaller starts.** Work on $T\le x<2T$. The inequalities give $b\gg T^\gamma$. Write $L_i=X_i/\operatorname{rad}(X_i)$ with the radical the product of distinct prime factors. Every prime of $\prod X_i$ divides $n-m$ by matching supports. Only 2 can occur in two positions, so

$$
b\mid \frac{\prod_i X_i}{\operatorname{rad}(\prod_i X_i)}
=\gcd(x,2)\prod_i L_i.
$$

If any $L_i\ge T^{1/7}$, the integer $H_i=\prod_p p^{\lfloor v_p(X_i)/2\rfloor}$ has $H_i^2\mid X_i$ and $H_i^2\ge L_i$. Summing $O(T/h^2+1)$ for $T^{1/14}\le h\le\sqrt{2T+2}$ gives $O(T^{13/14})$ such starts.

Otherwise $M_i=L_i\operatorname{rad}(L_i)$ divides $X_i$ and $\prod M_i\le T^{6/7}$. For fixed values $L_i$, the congruences define at most one class modulo the lcm, which is at least $\prod M_i/2$ whenever compatible. This gives $O(T/\prod M_i)$ starts. Sum over $\prod L_i\gg T^\gamma$ by inserting $(\prod L_i/T^\gamma)^{1-\eta}$ up to a constant. For every $0<\eta<1$ the single sum converges,

$$
\sum_{L\ge1}\frac{L^{1-\eta}}{L\operatorname{rad}(L)}
=\prod_p\left(1+\frac{1}{p(p^\eta-1)}\right)<\infty .
$$

This costs $O_\eta(T^{1-\gamma(1-\eta)})$. Choose $\eta$ small and sum dyadically, using $\gamma\le 1/18<1/14$.

**Larger starts.** Even without the $N_k$ restriction, on $T\le y<2T$ the radical of $\prod Y_i$ divides $y-x<y$. Hence $\prod (Y_i/\operatorname{rad}(Y_i))\gg T^2$. One factor is $\gg T^{2/3}$, so the same square-divisor sum starting at $h\gg T^{1/3}$ gives $O(T^{2/3})$ larger starts.

**Counting pairs.** When $N_k=1$, the same bound $O_\delta(X^{1-\delta})$ holds for the number of ordered pairs $x<y$ with $x\le X$. Indeed $n\mid m^k$ leaves at most $\tau(m^k)\ll_\epsilon m^\epsilon$ choices for fixed $k$. For the latter bound, $kv+1\le(k+1)^v\le p^{\epsilon v}$ for large primes, and each remaining prime costs a bounded factor. Absorb this loss by first using a slightly larger saving for starts.

## 6. Scope and reproduction

At slope one, $k=15$ and $d=1$, the 21 available monomials give a nonsingular square matrix, as checked exactly in [the controls](interpolation_controls.py). Taking $d=2$ breaks that obstruction. At $k=25$ the slope-one condition $i+j<6d$ leaves $3d(6d+1)$ monomials against $18d(d+1)$ rows. The full-row-rank certificate with a free column cannot work there. This does not exclude other constructions or dependencies between the rows.

For context, [a 21 December preprint on an explicit height threshold](https://hexagonmath.org/pdf/2612.05329v1) proposes a general cutoff for the larger center using a length comparison. The present arguments do not invoke that comparison or assume the preprint has been verified. They give a different inequality for arbitrary pairs in terms of two denominators.

Run from the repository root with C++17 and Python 3.9 or later, keeping assertions enabled. SymPy is needed for the controls only. Use one worker instead of four to reduce peak memory.

```sh
g++ -O3 -std=c++17 interpolation.cpp -o interpolation
g++ -O3 -std=c++17 -DDIRECT interpolation.cpp -o interpolation_direct
python3 interpolation.py 4 > /tmp/intervals.log
diff -u interpolation.log /tmp/intervals.log
python3 interpolation_controls.py > /tmp/controls.log
diff -u interpolation_controls.log /tmp/controls.log
```

The [control log](interpolation_controls.log) covers literal symbolic substitution, rational nullspaces and a third prime for the six smaller matrices. The same 2,700 test inputs per interval check the divisibilities for one integral polynomial per interval, including inputs outside that interval. These examples test the implementation. They do not prove the inequalities or replace independent review.
