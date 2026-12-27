# Restrictions on individual entries of the square pair

Use the hypotheses and notation of [the main note](README.md), including exactly eight changes and $Z\le M^{1/100}$. Let $t=1$ or $2$ and let $h$ be the shift with $|h-k|=t$. These claims concern **integer** powers.

* Neither $n/t$ nor $m/t$ can be a power of an odd prime exponent up to 47. The bound is 97 except possibly when $t=2$, the endpoint divisible by four switches sides and the tested entry at $k$ has valuation one at 2.
* If $k=+1$ then the squarefree part of $g$ is neither 1 nor 2. In particular neither $n/t$ nor $m/t$ can be a square, so integer exponents from 2 through 52 are all excluded.
* If $k=-1$ then $n\ne 4t z^4$ for every integer $z$. This last argument leaves general squares at this endpoint open.

## 1. Short factors of odd powers

Suppose $n=t x^\ell$ or $m=t x^\ell$ for an odd prime $\ell\le97$. The entry in the same triple at $h$ is
$$
t(x^\ell+\sigma)=t C E,\qquad
\sigma=(h-k)/t,\qquad C=x+\sigma,\qquad \gcd(C,E)\mid\ell.
$$
Here $E$ denotes the polynomial quotient. Thus for any prime of $C$ its full power in the entry is at most $t\ell C$. Also
$$
\tfrac12(M/(8Z))^{1/\ell}\le C\le2(2M)^{1/\ell}.
$$
The selected fall at $h$ cannot divide $C$ in the lower triple since its full power exceeds $M^{.46}$. Neither retained rise can divide $C$ in the upper triple since each full power exceeds $M^{.4}$. In the lower triple both rises are excluded for $\ell\ge7$ by $p^r>M^{.2}$. These comparisons use $M>2^{800}$.

For either triple the factors of $C$ outside the two rises therefore contribute at most $c_h$, apart from a possible extra 2. Indeed, unchanged powers divide $c_h$ and so does the upper power of a fall. The selected lower fall has already been excluded. For an extra 2 shared with $k$, the contribution to $C$ is at most $2Z$. In the case of an extra fall at $h$, $2^{\nu_2(X_h)}<4Z$ by (2) of the main note and $t=2$. In the case of an extra rise at $h$, its lower exponent is one and $2^{\nu_2(Y_h)}\le4F_h$. On the side of valuation one at $h$, $C$ is odd. Thus the loss can occur only in the exception stated above.

As $c_h< Z/(d^2 c_{h'})\le Z/45$, absence of both rises from $C$ gives $C<2Z^2/45$, or $C<Z/45$ without the exception. These contradict the displayed lower bound on $C$ for $\ell\le47$ and $\ell\le97$ respectively. For instance $(99/100)/47>2/100$ and $(99/100)/97>1/100$, with $\tfrac12\cdot8^{-1/\ell}\ge1/4$.

## 2. Cubes and fifth powers in the lower triple

For $\ell=3$ both rises cannot divide $C$ together. Their product in $X_h$ would exceed $M^{.4}$ while dividing $6C$. With at most one rise we have
$$
C\le(2Z^2/45)M^{.306}<M^{.326},\qquad C\ge M^{.33}/4>M^{.3275}.
$$

For $\ell=5$ we give the extra constant needed to exclude even a single rise. In the notation of [PR 114, §3](../gap-square/README.md), for either sign at $h$ the unrounded estimate gives
$$
\frac{D_h}{8c_h}>2^{-75/8} M^{2/5+13/1100}. \tag{1}
$$
This follows by retaining $6/11+47/1100$ as coefficient of $\log M$ in the height upper bound and absorbing $M/(M-1)$ by $2^{1/8}$. For the sole retained rise of that sign $p^{2r}\ge D_h/(8c_h)$.

Let $q$ be the selected rising prime at $k$. If its lower exponent is at least five then $g\ge 2^5\cdot3=96$ as $g$ has another prime divisor. Thus $Z>W\ge96^2\cdot6/4>2^{13}$ and $M>2^{1300}$. By (1), $p^r>6M^{.2}$. But a prime of $C$ contributes at most $5C$ for $p=5$ and at most $2C$ otherwise, both below $6M^{.2}$ since $n\le M$.

The alternative for $n=t x^5$ is $q=2,\ t=2,\ \nu_2(n)=1$. At $h$ the prime 2 falls and both retained rises are odd. Every prime of $D_h$ except the assigned rise then contributes through $c_h$, so $p^{2r}\ge D_h/c_h$. If $p=5$ the four selected extreme primes avoid 5. Besides the two distinct falling primes at $i,j$, $c_i c_j$ contains 2. As $g$ contains 2 and a further odd prime, $W\ge 2\cdot3^2\cdot7\cdot11>2^{10}$, using the least available odd prime in the squared position. Now $M>2^{1000}$ and the gain of 8 in (1) gives $p^r>6M^{.2}$ again. All other retained primes are odd and different from 5, so if one divides $C$ it has $p^r\le C\le (M/2)^{1/5}+1<M^{1/5}$. This proves the claimed exclusions.

## 3. Quadratic factorizations

For $k=+1$, if the squarefree part of $g$ equals $t$, then $n=t A^2$ and $X_h=t(A-1)(A+1)$. For $k=-1$, if $n=4t z^4$ set $A=2z^2$ so that
$$
X_h=t(2z^2-2z+1)(2z^2+2z+1).
$$
Take $z$ positive. In either case choose a factor $C$ avoiding the selected falling prime at $h$, except possibly a single factor 2 which is already in $g_h$. This is possible since the two factors have gcd at most 2. Thus $C/\gcd(C,g_h)\le4Z$ by (2) of the main note, as only the extra fall at 2 can cost anything. Also $C\ge A/2$ and $|C-A|\le3\sqrt A$.

Write $g_h/C=u/v$ in lowest terms. Then $v\le4Z$, $u\le32 Z^2$ by $g_h\le\sqrt{2MZ}$ and $A\ge\sqrt{M/(8Z)}$. The rational number
$$
R_0=\frac{t C^2}{Y_h}=\frac{t c_h v^2}{F_h u^2}
$$
has denominator at most $1024 Z^5$. Since $|t C^2-n|\le18 M^{3/4}$, $Y_h-\Delta=n+t_h$ and the geometric mean of $Y_i,Y_j$ differs from $Y_h$ by at most one,
$$
|1-R_0-\sqrt{W/Z}|\le40 M^{-1/4}.
$$
But $\sqrt{W/Z}$ is irrational since $Y_iY_j$ is a product of consecutive integers greater than one. Consequently
$$
2^{-20}Z^{-10}\le |Z(1-R_0)^2-W|\le160 Z M^{-1/4}.
$$
This contradicts $M>2^{800}$ and $Z\le M^{1/100}$. Finally $n$ and $m$ have the same squarefree part as $g$, proving the square statement for both entries when $k=+1$.
