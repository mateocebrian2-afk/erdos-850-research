# Erdős #850 | The four extreme roles and the six Pell indices

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Results

Let $M>N\ge3$ be integers with $X_h=N+h$ and $Y_h=M+h$ having the same prime divisors at $h=-1,0,1$. Fix consecutive shifts $i<j$, with remaining endpoint $k$. Write
$$
g_h=\gcd(X_h,Y_h),\quad F_h=Y_h/\gcd(Y_h,X_h^2),\quad Z=F_iF_j,\quad
n=X_k,\quad m=Y_k,\quad g=g_k .
$$
Assume
$$
Z\le M^{1/100},\qquad n=g a^2,\quad m=g b^2,\quad (a,b)=1,
$$
and exactly **eight distinct primes** change exponent at some shift. Each prime is counted once. Put $x=\log M$ and $L=\log(4Z)$.

**Effective size bound.** At every height, irrespective of how many other primes occur, [the local argument](LOCAL.md) gives
$$
\boxed{2\text{ or }3\text{ changes}\quad\Longrightarrow\quad x<10^6L^2.}
$$
This removes the logarithmic factor in [PR 117, part B](../gap-nine/README.md). In particular $x\ge10^6L^2$ requires **at least ten primes in total**. This applies eventually if $\log Z=o(\sqrt{\log M})$.

**Pell indices.** For two entries $A,A+d$ of a single triple, $d=1,2$, put
$$
D=\operatorname{sf}(A(A+d)),\quad
\theta=\frac{2A+d+2\sqrt{A(A+d)}}d=\epsilon_D^r,
$$
where $\operatorname{sf}$ keeps primes of odd exponent and $\epsilon_D>1$ is the least totally positive unit above one of the full quadratic integer ring at this embedding. The product is nonsquare, and $\theta$ is a totally positive unit since its trace is an integer and its norm is one. The index $r$ is a positive integer by minimality, as in [PR 110](../gap-one/README.md).

Suppose now that **at most nine primes occur in total**, including unchanged primes. Along any sequence of such matches with $M\to\infty$ the following hold.

* All six $D$ tend to infinity, including those from pairs on the side opposite the large fixed prime power. See [the fixed-field argument](FIELDS.md).
* All three pairs in the **lower** triple eventually have index **one**.
* In the **upper** triple, every pair eventually has index $1$, $2$ or a single prime $\ell\ge101$. Index 2 is restricted to $(M,M+1)$ with $k=-1$, $M+1$ a square and the changing small prime selected in the pair. There are stronger bounds on $\ell$ in §6.
* If the changing member of $\{2,3\}$ is the selected rise at $k$, **all six indices are eventually one**. For the switch with $\nu_2(n)=1$, 2 selected at $k$ and $3\nmid g$, [a separate resultant](SWITCH.md) forces the prime exponent $l$ in $n=2q^l$ to grow at least as fast as a constant times $\sqrt{x/\log x}$.

There is no effective cutoff for the index conclusions. In particular these results still allow all six pairs to be fundamental in large fields. None of the four extreme roles is excluded outright, and the general problem remains open.

## 2. What the prime counts imply

For the index results work at sufficiently large heights. By [PR 117, part A](../gap-nine/README.md) there are exactly nine primes. One of 2 and 3 changes, the other is the only unchanged prime. The changing one, denoted by $p$, has one of the following selected roles. Put $S=\{2,3\}$.

| Role of $p$ | Entry with large power of $p$ | Strict lower bound for that power |
|---|---|---|
| Fall at $i$ | $X_i$ | $M^{0.46}$ |
| Fall at $j$ | $X_j$ | $M^{0.46}$ |
| Fall at $k$ | $n$ | $M^{0.96}$ |
| Rise at $k$ | $m$ | $M^{0.96}$ |

For a fall in the pair even the power in $X_h/g_h$ exceeds $M^{0.46}$. Thus [FIELDS](FIELDS.md) applies in each row, passing to fixed roles if needed. No prime is assumed fixed outside $S$. Also 5 is absent and $M\equiv\pm2\bmod5$ by [PR 115, PARITY §2](../gap-escape/PARITY.md).

For the review of PR 117, [INPUTS.md](INPUTS.md) derives the four selected powers and both real comparisons in one place.

Here are the other quantitative inputs from [PR 115, §2](../gap-escape/README.md), [its individual power note, §2](../gap-escape/ENTRIES.md), and [PR 112, §2](../gap-signs/README.md). Put $t_h=h-k$, $c_h=g_h/\gcd(g_h,Y_h/g_h)$, $d_0=(M-N)/(g_i g_j)$ and $W=d_0^2c_ic_j$. Then
$$
0<W<Z,\quad \frac WZ=\frac{(M-N)^2}{Y_iY_j},\qquad
g^2c_ic_j\le4W,\quad c_hY_h=F_hg_h^2,\quad
X_h\ge M/(4Z)\ \text{at all three positions}.
$$

In this note mark the following full prime powers in the six entries.

* In $X_h$ at $h=i,j$, mark one selected fall greater than $M^{0.46}$ and two retained rises, each between $M^{0.205}$ and $M^{0.306}$. The strict lower exponent here is asymptotic. It follows from $p_0^{2r}>2^{-75/8} M^{2/5+13/1100}$ for either retained prime $p_0$ with lower exponent $r$.
* In $Y_h$ at $h=i,j$, mark the two retained rises, each greater than $M^{0.4}$. In $n$ and $m$ mark the selected power greater than $M^{0.96}$ on each side.

The part left after removing the marked powers from an entry will be called its remainder. This is a product of the other full prime powers of that entry. We record the precise bounds.

1. In $X_h$, $h=i,j$, the remainder is supported on $S$ and is $O(Z^2)$. Only the unchanged prime and possibly a secondary occurrence of 2 are left. Unchanged powers divide $c_h$. An extra fall at 2 has full power below $4Z$ by the overlap estimate of PR 115, and an extra rise has lower power 2.
2. In $n$ or $m$ the remainder divides $g$ except possibly in $m$ when a secondary rise at 2 is removed from $m/g$. In that case the remainder is at most $4Zg$. If $p$ is the selected rise at $k$, the remainder in $n$ is supported on $S$.
3. For $Y_h$, $h=i,j$, the remainder divides $c_h$ unless there is a secondary rise at 2 at $h$. In that case it is at most $4F_hc_h$ since the lower exponent of 2 is one. There is at most one upper position with a secondary rise. All upper remainders are therefore $O(Z^2)$, and in any two upper entries at least one remainder is $O(Z)$.
4. In any upper entry the remainder contains at most one prime outside $S$. At $h=i,j$ this can only be the selected fall, and at $k$ it can only be the other selected prime at $k$.

We use $d$ below exclusively for the distance between entries of a Pell pair.

## 3. Short factors in a Pell pair

For the trace polynomials $V_0=2,V_1=T,V_{a+1}=T V_a-V_{a-1}$ we have $V_a(z+z^{-1})=z^a+z^{-a}$. Suppose an odd prime $\ell$ divides the index $r$ and put
$$
z=\epsilon_D^{r/\ell},\qquad T=z+z^{-1}\in\mathbb Z,\qquad
B_\ell(T)=1+\sum_{a=1}^{(\ell-1)/2}V_a(T).
$$
Here $T\ge3$. Factoring the geometric sum gives
$$
4A=d(T-2)B_\ell(T)^2,\qquad
4(A+d)=d(T+2)B_\ell(-T)^2. \tag{1}
$$
Call $T-2,T+2$ the short factors on their respective sides. They are $O(M^{1/\ell})$ uniformly, since $\theta\le 4(M+1)+2$ and $\ell=O(x)$ by $T\ge3$. For fixed $\ell$ they are also $\gg M^{0.99/\ell}$ in the lower triple and $\gg M^{1/\ell}$ in the upper triple.

Suppose $\ell\ge5$. On either side a prime common to the short factor and its corresponding $B_\ell$ must be $\ell$ since $B_\ell(2)=\ell$. If $\ell$ divides the short factor it divides $B_\ell$ to exactly the first power. Indeed $V_a'(2)=a^2$ by the recurrence, so $B_\ell'(2)=\ell(\ell^2-1)/24$ is a multiple of $\ell$. Thus the full power in the entry of any prime dividing the short factor is at most $\ell^2(T+2)$. Also neither 2 nor 3 divides $B_\ell(\pm T)$. To see this, reduce the geometric sum using a root $z$ of $z^2-(\pm T)z+1$ over the field with 4 or 9 elements. The order divides 3 or 8, coprime to $\ell$, and at $z=1$ the sum is $\ell$.

For $\ell=3$ we have $B_3(T)=T+1$. The only possible common prime is 3. If its exponent in the short factor exceeds one, it occurs exactly once in the corresponding $B_3$. If that exponent is one, its cost in the short factor is just 3 regardless of the entry's full valuation.

### Lower short factors

Every lower pair includes some $X_h$ at $h=i$ or $j$. For $\ell=3$, its selected fall cannot contribute to its short factor except possibly one factor 3, since $0.46>1/3$. Its retained rises are outside $S$, so if both contributed, their full powers would divide the short factor, impossible since $2\cdot0.205>1/3$. Including the remainder leaves that short factor $O(M^{0.306}Z^2)=O(M^{0.326})$, contradicting the lower exponent $0.99/3$. For $\ell=5$ no marked prime can contribute by $0.205>1/5$. The remainder is again too small. For $\ell\ge7$, even varying with $M$, no marked prime can contribute at **either** entry since $O(x^2 M^{1/7})=o(M^{0.205})$.

### Upper short factors

For $\ell=3$ use an entry $Y_h$ at $h=i$ or $j$. Its two marked primes lie outside $S$ and have full powers greater than $M^{0.4}$, so neither contributes to the short factor. The remainder is too small. For every $\ell\ge5$ both short factors avoid all marked primes by the same uniform comparison, now using $O(x^2 M^{1/5})$. Each short factor therefore divides four times the corresponding remainder. The factor four allows the normalization in (1).

## 4. A fixed prime in the omitted entry

We will need the following implication when a chosen Pell pair omits the entry $E$ with the large power from the table in §2. For sufficiently large matches no odd prime $\ell$ divides that pair's index.

Indeed, in the notation of §3,
$$
V_\ell(T)-c=b_0 E,\qquad
(c,b_0)\in\{(0,2),(6,4),(-6,4)\}.
$$
For the two endpoints the omitted entry is the center. For a consecutive pair its trace is four times the omitted endpoint plus or minus six.

First bound $\ell$ uniformly. Let $\xi,\xi^{-1}$ be the roots of $U^2-cU+1$. They are fixed algebraic units, with $\xi=\pm\sqrt{-1}$ if $c=0$ and lying in $\mathbb Q(\sqrt2)$ otherwise. From
$$
(z^\ell-\xi)(z^\ell-\xi^{-1})=b_0 E z^\ell
$$
one of the two differences has $p$-adic valuation times $\log p$ greater than $0.23x$.

For $c=\pm6$, $z,\xi$ are multiplicatively independent for sufficiently large matches. Otherwise a nonzero power of the real quadratic unit $z>1$ would belong to $\mathbb Q(\sqrt2)$, forcing $D=2$ since no such power of $z$ is rational. This contradicts [FIELDS](FIELDS.md). Apply [Bugeaud–Laurent in the form of LOCAL §5](LOCAL.md) to the indicated difference, with exponents $\ell,1$. The total degree is at most four, $p$ is 2 or 3, the height parameters may be $2+\log z,\, 2+h(\xi)$, and the normalized parameter is $O(\ell+1)$. Since $\log z=O(x/\ell)$ and $\ell=O(x)$ we obtain
$$
x\ll (x/\ell)(1+\log\ell)^2 .
$$
Thus $\ell$ is bounded. For $c=0$ and $\ell\ge5$, a simpler argument suffices. Modulo $p=2,3$ the root corresponding to $T$ has order dividing 3 or 8 as in §3. Since $z^{2\ell}=-1$ in the residue field and $\ell$ is odd and coprime to those orders, $z^2=-1$ there. Thus $p\mid T$ and $V_\ell(T)/T$ is a $p$-adic unit by the linear coefficient $(-1)^{(\ell-1)/2}\ell$ of this odd polynomial. Hence $E$ cannot have the required valuation since $T=O(M^{1/\ell})$. This too leaves only bounded $\ell$.

Fix $\ell$ on an infinite subsequence. The polynomial $V_\ell(T)-c$ has simple roots, as its only possible critical values before subtracting $c$ are $\pm2$ by differentiation of $V_\ell(z+z^{-1})$. At $z=\pm1$ the trace itself has value $\pm2$. Passing to a convergent subsequence in $\mathbb Z_p$ gives a fixed algebraic root $\alpha$ with
$$
\nu_p(T-\alpha)\log p\ge0.46x-O(1).
$$
This follows by dividing the polynomial by $T-\alpha$ and using simplicity. Apply the [Subspace Theorem](FIELDS.md) to $(T,1)$, with coordinate projections at infinity and $X-\alpha Y,Y$ at $p$. Their product is $O(\exp((1/\ell-0.46)x))$ since $T=O(M^{1/\ell})$. This is at most $T^{-1/4}$ eventually even at $\ell=3$. The theorem permits only finitely many $T$, contradicting growth for fixed $\ell$.

## 5. All lower indices are one

First suppose the index is even. The trace of the square root of the unit is an integer $2B$, since its square equals $4(A+d)/d$, an even integer. Thus
$$
A+d=dB^2,\qquad A=d(B-1)(B+1).
$$
If the smaller entry is $n$, no prime power there can exceed $4(B+1)$ since the factors have gcd at most two. This contradicts the marked power in $n$.

Otherwise $A=X_h$ with $h=i$ or $j$. Choose $C_0=B-1$ or $B+1$ avoiding the selected fall, allowing a single factor 2 if the selected fall is 2. That factor already divides $g_h$ by matching. In $X_h/g_h$ the only additional fall can be a power of 2 below $4Z$, so $C_0/\gcd(C_0,g_h)\le4Z$. Write $g_h/C_0=u/v$ in lowest terms. Then $v\le4Z$ and $u\ll Z^2$ since $g_h\le\sqrt{2MZ}$ and $B\gg\sqrt{M/Z}$. As in [PR 115, ENTRIES §3](../gap-escape/ENTRIES.md),
$$
R_0=\frac{d C_0^2}{Y_h}=\frac{d c_h v^2}{F_h u^2}
$$
has denominator $O(Z^5)$. Since $d C_0^2=X_h+O(\sqrt M)$ and $Y_i,Y_j$ differ by one,
$$
1-R_0=\sqrt{W/Z}+O(M^{-1/2}).
$$
But $Y_iY_j$ is nonsquare, so $\sqrt{W/Z}$ is irrational. Therefore
$$
Z^{-10}\ll |Z(1-R_0)^2-W|\ll Z M^{-1/2},
$$
which is impossible for $Z\le M^{1/100}$ at large heights.

By §3 any odd prime divisor $\ell$ of a lower index must be at least seven. If the large power of $p$ in §2 is in the lower triple, the pair either contains it or omits it. Containment is impossible since $p\in S$ cannot divide $B_\ell(\pm T)$ and the short factor cannot carry the marked power. Omission is excluded by §4.

In the last role, $p$ rises at $k$. All three lower remainders are then supported on $S$. Both short factors are supported on $S$ by §3. This forces $D$ to be supported there too by (1), contradicting [FIELDS](FIELDS.md). This finishes the lower triple.

## 6. Upper odd indices

For an odd prime $\ell$ dividing an upper index, §3 and the remainder bounds force $\ell\ge101$. Indeed one upper remainder in the pair is $O(Z)$, whereas the corresponding short factor is $\gg M^{1/\ell}$ for each fixed $\ell$. This excludes all primes through 97. Some refinements follow by tracking the same factors.

| Upper pair | Condition | Necessary bound |
|---|---|---|
| $i,j$ | Neither has a secondary rise at 2 | $\ell>200$ |
| $k,h$ | Neither has a secondary rise at 2 | $\ell>300$ |
| $k,h$ | A secondary rise at 2 occurs at $h$ | $\ell>200$ |

Indeed in the first case multiply the short factors and use $c_ic_j\le Z$. In the second use the square of the factor at $k$ times the other factor, bounded by $4^3g^2 c_h\ll Z$. In the third, the factor at $k$ alone is $O(\sqrt Z)$. As 200 and 300 are composite, the inequalities are strict. These comparisons exclude only finite lists of primes and require no uniform lower estimate in growing $\ell$.

There is an additional order restriction. In either member of an upper pair with an odd index divisor $\ell$, every marked prime $q$ is outside $S$, has **even** upper exponent and satisfies $q\equiv\pm1\bmod 2\ell$. Indeed a marked prime can only occur in the corresponding squared $B_\ell$ in (1). For a root $z$ with $z+z^{-1}=T$ or $-T$ modulo $q$, the geometric sum forces $z^\ell=1$, and $z\ne1$ since $q$ does not divide the short factor. The Frobenius map fixes $z$ or inverts it. Thus $\ell$ divides $q-1$ or $q+1$ and both are even. In particular if the pair contains $m$, the selected rising prime at $k$ has positive even exponent in $n$ too, by the square ratio.

Suppose two odd primes $\ell_1,\ell_2$, possibly equal, have product dividing $r$. Take $t$ to be the trace of $\epsilon_D^{r/(\ell_1\ell_2)}$. At the first step of (1) with $\ell_1$, $T=V_{\ell_2}(t)$. Then
$$
T-2=(t-2)B_{\ell_2}(t)^2,\quad T+2=(t+2)B_{\ell_2}(-t)^2 .
$$
Each left side contains at most one prime outside $S$, by §§2–3. Each $B_{\ell_2}(\pm t)$ is prime to 6 and contains a prime not dividing its corresponding $t\mp2$. Indeed any shared prime is $\ell_2$ with exponent one in $B_{\ell_2}$, and $|B_{\ell_2}(\pm t)|>\ell_2$. For the size, choose $z>1$ with $t=z+z^{-1}$, so $z>2$. Writing $b=(\ell_2-1)/2$, even the alternating geometric sum has absolute value $(z^{b+1}+z^{-b})/(z+1)>2^{b-1}>\ell_2$ since $\ell_2\ge101$.

Consequently $t-2,t+2$ are both supported on $S$. This forces $D=\operatorname{sf}(t^2-4)$ to be supported there, impossible by [FIELDS](FIELDS.md). The identity for $D$ follows since a positive power of $\epsilon_D$ different from one generates the same real quadratic field. This excludes every composite odd part.

If $p$ is the selected rise at $k$, any upper pair containing $m$ would have to put its marked $p$-power into the short factor, impossible as in §5. The pair omitting $m$ is covered by §4. Hence in that role no upper index has an odd prime divisor.

## 7. Upper even indices

The factorization in §5 again gives $A+d=dB^2$ and $A=d(B-1)(B+1)$. If $A=m$, the marked power in $m$ is too large. If $A+d=m$, then $k=1$ and $m/d$ is a square, contrary to [PR 115, ENTRIES](../gap-escape/ENTRIES.md). Thus the pair must be $i,j$. Since $M\equiv\pm2\bmod5$, the center cannot be a square. We must have
$$
k=-1,\qquad Y_i=M=B^2-1,\qquad Y_j=M+1=B^2,\qquad m=B^2-2.
$$

The small prime $p$ cannot be selected at $k$. Indeed $3\nmid m$. If $p=2$ were selected there, $B$ would be even and $\nu_2(m)=1$, so 2 would have to be the selected fall, with $m=2q^b$ for a prime $q>3$ and $q^b>M^{0.96}$. The exponent $b$ exceeds three since $q\mid g\le2\sqrt Z$. But
$$
2(B/2)^2-1=q^b
$$
contradicts [Bennett and Skinner, Proposition 8.1, p. 46](https://personal.math.ubc.ca/~bennett/BS.pdf#page=24). Thus the remaining role is a selected fall in $i,j$.

If $4\mid r$, let $t$ be the trace of the fourth root. Then $4Y_i=t^2(t-2)(t+2)$ since $V_4(t)-2=t^2(t^2-4)$. Here $t\asymp M^{1/4}$. The odd prime factors of $t-2$ occur in neither other factor, so they cannot include either retained rise of $Y_i$. Those rises are odd. This gives $t-2\le4$ times the remainder in $Y_i$, impossible by §2.

Finally suppose $2\ell\mid r$ for an odd prime $\ell$. Let $t$ be the trace of $\epsilon_D^{r/(2\ell)}$. For the $\ell$ step in §3 the short factors are $T-2=(t-2)(t+2)$ and $T+2=t^2$. If the selected small prime falls at $i$, the first factor is supported on $S$ since the remainder in $Y_i$ is. Thus $D=\operatorname{sf}(t^2-4)$ is bounded. If it falls at $j$, $t$ is supported on $S$, and at least one of $t-2,t+2$ is also supported on $S$. Indeed the first short factor has at most one prime outside $S$ and no odd prime divides both $t-2$ and $t+2$.

Two positive integers supported on $\{2,3\}$ at distance two are bounded. If both are odd, they are powers of 3 including 1 and coprimality forces a 1. If both are even, divide by two to get consecutive coprime integers supported on $\{2,3\}$. Apart from a 1 they are $2^a,3^b$. For $a\ge3$ reduction modulo 8 forces $3^b=2^a+1$ and $b$ even. The two powers of two $3^{b/2}\pm1$ then differ by two, hence are 2 and 4. Thus $t$ is bounded, again contradicting [FIELDS](FIELDS.md). This rules out $2\ell$ and finishes the classification.

## 8. Reproduction and limits

Run in this directory with Python 3.9 or later, assertions enabled, and Bash.

~~~sh
set -eo pipefail
python3 check.py | diff -u check.log -
python3 local.py | diff -u local.log -
~~~

[check.py](check.py) certifies the real and finite ranks for the fixed-field argument by exact modular elimination, including both choices of $k$, both triples and all three pairs. It also checks the exponent margins and samples the trace identities. The identities for general degrees follow from §3. [local.py](local.py) checks constants for the explicit bound. No numerical experiment certifies the use of the Subspace Theorem or the conclusion for all heights above an unspecified threshold.
