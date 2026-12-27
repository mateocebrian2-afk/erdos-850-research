# Erdős #850 | Eight changes with coprime half-exponents

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Results

Let $M>N\ge3$ be integers with $X_h=N+h$ and $Y_h=M+h$ having the same prime divisors for $h=-1,0,1$. Choose consecutive shifts $i<j$, leaving the endpoint $k$. Define
$$
g_h=\gcd(X_h,Y_h),\qquad F_h=Y_h/\gcd(Y_h,X_h^2),\qquad Z=F_iF_j.
$$
Assume
$$
Z\le M^{1/100},\qquad n=X_k=g a^2,\quad m=Y_k=g b^2,\quad
g=g_k,\quad \gcd(a,b)=1.
$$
Suppose exactly eight distinct primes change multiplicity, counting each prime once. Let
$$
e_h=\gcd_{p\mid g_h}|\nu_p(Y_h)-\nu_p(X_h)|.
$$
Thus $e_h$ is the largest exponent of a rational power representing $Y_h/X_h$. The half-exponents at $k$ are coprime when $s=e_k/2=1$. The results below include this case and allow arbitrary $s$.

**At every height.** By [PR 114](../gap-square/README.md) every prime divisor of $s$ is at least 101. We obtain the following restrictions at the other shifts and on the entries themselves.

* Every prime divisor of **either** $e_i$ or $e_j$ is at least **53**. If $e_h>1$, both rising primes selected at the other member of the pair are $1\bmod 2e_h$, with an exact order statement in §3.
* [Individual powers](ENTRIES.md) shows that for $t=1,2$ neither $n/t$ nor $m/t$ is an integer power of odd prime exponent up to 47. For $k=+1$ neither is a square either. The case $k=-1$ has a different restriction.

**For sufficiently large matches.** For any fixed finite set $S$ of primes, **at most one of the eight changing primes belongs to $S$**. In particular 2 and 3 cannot both change. Both occur in any three consecutive integers. Consequently the triples must use at least **nine distinct primes in total**, including at least one of unchanged multiplicity. If any of the three squarefree parts of $ab,X_iY_i,X_jY_j$ has all its prime factors in a fixed finite set, the total rises to **at least ten** for sufficiently large $M$. See [the parity argument](PARITY.md) for this consequence and simultaneous sign tests when $s=1$. There is no effective height cutoff for these conclusions. The [fixed prime argument](FIXED.md) uses the Subspace Theorem and gives a stronger bound on the product of the contributions even with more than eight changes.

These results leave open coprime exponents, including $s=e_i=e_j=1$, and do not resolve the general problem.

## 2. The eight primes

Write $\Delta=M-N$, $t_h=h-k$, $d=\Delta/(g_i g_j)$, $c_h=g_h/\gcd(g_h,Y_h/g_h)$ and $W=d^2c_ic_j$. By [PR 112, §§2 and 6](../gap-signs/README.md) and [PR 114, §§2–3](../gap-square/README.md),
$$
\begin{gathered}
c_hY_h=F_hg_h^2,\quad W/Z=\Delta^2/(Y_iY_j)<1,\quad g\mid 2d,\qquad
g\ge6,\quad g c_h\ge30,\quad dc_h\ge15,\\
M\ge Z^{100}>2^{800},\quad n\ge M/(4Z),\quad
\sqrt{M/(2Z)}\le g_h\le \sqrt{2MZ},\quad X_h/g_h>M^{19/40}\quad(h=i,j).
\end{gathered}
$$
The integer $d$ is positive. Write $r=\nu_p(X_h)$, $w=\nu_p(Y_h)$. At each $h=i,j$ the primes with $w>r$, discarding 2 if it also changes at $k$, consist of two primes, one from each sign $b\pm a$. We call these the retained rises. Each satisfies
$$
p^r>M^{1/5},\qquad p^w>M^{2/5},\qquad p^r< M^{306/1000}. \tag{1}
$$
The upper bound follows from $g_h\le\sqrt{2MZ}$ and the other rise. There is also one selected fall at each $h=i,j$ with $r>40w$. At $k$ one fall with $r>100w$ and one rise with $w>100r$ complete the list of eight distinct primes.

An extra changing occurrence can only be 2 at even endpoints. If 2 rises at $h$ and changes at $k$, then $r=1$. Indeed the upper valuation at $k$ is one, forcing the lower valuation there to exceed one. If 2 falls at $h$ and changes at $k$, it rises at $k$ and
$$
2^{\min(\nu_2(X_h),\nu_2(m))}\mid 4Z-2W. \tag{2}
$$
This follows by reducing $Z\Delta^2=WY_iY_j$ modulo that power. In this situation one of the two occurrences is selected and the other is extra. We select the one with the larger power, as justified next. To see the size assertion without relying on a choice of witnesses, use the four disjoint supports in [PR 113, PAIRS §2](../gap-extremes/PAIRS.md), with full supports. After removing the smaller overlap, all four supports are singletons, since the four retained rises are separate. Their remaining powers in $X_i/g_i,X_j/g_j,n/g,m/g$ are respectively larger than $M^{46/100},M^{46/100},M^{96/100},M^{96/100}$, by dividing their original bounds by $4Z$. For the last two use $g\le 2\sqrt Z$ and $2<M^{1/800}$. These singletons give the selected extremes, since the opposite prime powers at falls in the pair divide $c_h\le Z$, and those at $k$ divide $g$.

## 3. Powers inside the pair

Fix $h=i$ or $j$, let $h'$ be the other shift of the pair. The integer $e_h$ is odd. Otherwise $Y_h/X_h$ and $Y_k/X_k$ would both be squares, impossible by [PR 111, LOWER §1](../gap-split/LOWER.md) applied to their common pair field.

Let $\ell\ge3$ divide $e_h$. Write $X_h=g_h A^\ell$, $Y_h=g_h B^\ell$ in lowest ratio terms. Then
$$
B^\ell=\sqrt{Y_h F_h/c_h}\le\sqrt{2MZ},\qquad B^\ell-A^\ell=d g_{h'} .
$$
No retained rising prime $p$ of $h'$ divides $B-A$. Otherwise lifting the exponent gives $p^r\le\ell(B-A)$ since $g_h,g_{h'}$ are coprime. For 2 the odd exponent leaves the valuation unchanged. But $\ell<\log M$, $B\le(2MZ)^{1/6}$ and $(\log M)(2MZ)^{1/6}<M^{1/5}$ for $M>2^{800}$ by monotonicity. This contradicts (1).

In particular, writing $Y_h/X_h=(B_0/A_0)^{e_h}$ in lowest terms, $B_0/A_0$ has order exactly $e_h$ modulo either retained rising prime of $h'$ if $e_h>1$. Indeed a proper order divides $e_h/\ell$ for some prime $\ell\mid e_h$, contrary to the preceding paragraph. Thus the primes are $1\bmod 2e_h$.

It remains to exclude $3\le\ell\le47$. Since nonrising powers of $g_{h'}$ divide $c_{h'}$, we have $B-A\mid\eta d c_{h'}$, where $\eta=2$ if a rise at 2 was discarded at $h'$, and 1 otherwise. Put $v=A/B$. Using $\Delta=Y_h(1-v^\ell)$ we find
$$
Z\ge\frac{d c_h B}{\eta}\frac{Y_{h'}}{Y_h}\frac{1-v}{(1-v^\ell)^2}
>\frac{2d c_h B}{57\eta}. \tag{3}
$$
For the last bound $Y_{h'}/Y_h>99/100$. If $v<2/3$ the last fraction exceeds $1/3$. Otherwise Cauchy applied to $\sum_{j=0}^{46}v^j$ gives $(1-v^{47})^2\le47(1-v)/(1+v)$, so the fraction is at least $5/141$.

Since $c_{h'}\ge2$ and $d\ge3$,
$$
Z^{100}\le M<2c_h B^{94}<Z B^{94}.
$$
Hence $Z<B^{94/99}$ and $B^{5/99}<57/15$ by (3). Thus $B,Z<2^{40}$ and $M<2^{3800}$. Also $d c_h<57\eta/2$. For $\eta=1$, $c_h\ge2$ implies $g<29$. For $\eta=2$, $h'$ and $k$ are even endpoints, $h$ is the odd center, and $c_h\ge3$, so $g<38$. In this case $g$ cannot have three distinct prime factors because $g,c_h$ are coprime and $g c_h$ would be at least 210, contradicting $d c_h<57$. Thus in either case $g$ has exactly two distinct prime factors.

## 4. Finite exclusion

The two opposite changes at $k$ now give $n=g p^{2a_0}$ and $m=g q^{2b_0}$ with $p,q$ the two prime divisors of $g$ in either order and $a_0,b_0\ge1$. Enumerate
$$
6\le g<38,\quad 2^{799}\le m<2^{3801},\quad
\lfloor m/2^{43}\rfloor\le n<m,\quad k=\pm1 .
$$
This contains the required range since $n\ge M/(4Z)$, $m\le 2M$ and $Z<2^{40}$. At the central shift we must have
$$
2^{42}\gcd(n-k,m-k)^2\ge m
$$
by $g_0^2\ge M/(2Z)$. None of the 821,540 oriented cases passes this necessary condition. This proves §3. Every integer between 2 and 52 has a prime divisor below 53.

Run `python3 check.py` in this directory using the Python standard library and compare with [check.log](check.log). The finite exclusion is part of the proof. Other numerical checks support the estimates and do not certify the use of the Subspace Theorem.
