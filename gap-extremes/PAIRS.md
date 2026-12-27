# Four sets of changing primes and six comparisons

## 1. Statement

Use the matching triples, consecutive shifts $i,j$, remaining endpoint $k$ and quantities of [the main note](README.md), §2. **No power assumption** is needed unless specified. Assume $Z\le M^{1/100}$ and let
$$
x=\log M,\qquad L=\log(4Z),\qquad E=L^3(1+\log(4x)).
$$
The main note's preliminary bound $M\ge Z^{100}>2^{800}$ follows here too, since the four distinct extreme primes used in that bound require no square hypothesis. Call $r>40w_p$ at $i$ or $j$, and $r>100w_p$ or $w_p>100r$ at $k$, the extreme changes. Write $T$ for the number of distinct primes changing anywhere.

Let $b_0$ be a guaranteed number of distinct near rises at $i,j$ with $3r/2<w_p<5r/2$, omitting 2 if it also changes at $k$. By [PR 112, §6](https://github.com/mateocebrian2-afk/erdos-850-research/blob/0ec042293a69c1ba4372cc3a99987860863cf141/gap-signs/README.md), we may take $b_0=2$ always, 3 for a square ratio at $i$ or $j$, and 4 for a square at $k$. The main note gives $b_0=4,6,4,8$ for its respective four rows.

**Proposed bounds.** For every applicable choice of $b_0$,
$$
\begin{array}{ll}
T\le b_0+4 &\Longrightarrow x<2\cdot10^{11} E,\\
T\le b_0+6 &\Longrightarrow x<14\cdot10^{12} E,\\
\text{at most six distinct extreme primes} &\Longrightarrow x<2\cdot10^{14} E .
\end{array} \tag{1}
$$
In particular, for a square at $k$, $x\ge 14\cdot10^{12} E$ requires **at least eleven distinct changing primes**. If $x\ge 2\cdot10^{14} E$, at least seven must be extreme even without a square hypothesis. These are strong restrictions on the size of $Z$ relative to $M$. The bounds in (1) do not exclude eight changes throughout $Z\le M^{1/100}$.

For unbounded $M$, if $\log Z=o((x/\log x)^{1/3})$, all three exclusions apply eventually. Section 5 gives a version for any fixed count and an estimate for growing counts.

## 2. Selecting disjoint supports

Consider the four integers $V_s=B_s A_s^{e_s}$ in this table.

| $s$ | $A_s$ | $B_s$ | $e_s$ | $V_s$ |
|---:|---|---|---:|---|
| 1 | $X_i/g_i$ | $F_j c_i$ | 2 | $ZX_i^2/Y_i$ |
| 2 | $X_j/g_j$ | $F_i c_j$ | 2 | $ZX_j^2/Y_j$ |
| 3 | $n/g$ | $g$ | 1 | $n$ |
| 4 | $m/g$ | $g$ | 1 | $m$ |

The first two supports are falls in the pair. The last two are falls and rises at $k$. By matching, the first two radicals divide $c_i,c_j$, respectively, while the last two radicals are coprime divisors of $g$.

We use either the full supports or only the extreme primes in each. For the latter, move excluded prime powers of $A_s$ into $B_s$, raised to $e_s$, keeping $V_s$ unchanged. At the first two positions the removed part of $A_s$ is at most $c_h^{39}$ by the formula for $\nu_p(c_h)$. At the last two it is at most $g^{99}$. All four remaining integers exceed $4Z$. In fact by PR 112, §6, the first two exceed $M^{19/40}/Z^{39}$ and the last two are at least $M/(4Zg^{100})$. Use $2<M^{1/800}$ and $g\le2\sqrt Z$.

In either version only 2 could be shared. Two falls at even endpoints would require both lower entries to be multiples of four, which is impossible. Thus the sole possible overlap is a fall at the endpoint $h$ in the pair and a rise at $k$. Put $B=2^{\min(\nu_2(X_h),\nu_2(m))}$. Modulo $B$, we have $m\equiv0$, $n\equiv-t_h$, $\Delta\equiv t_h=\pm2$ and $Y_iY_j\equiv2$. Hence
$$
B\mid4Z-2W,\qquad 0<4Z-2W<4Z.
$$
Move the smaller of the two remaining powers of 2 into its coefficient as above. It is at most $B$, so both supports remain nonempty.

Write $V_s=C_s D_s^{e_s}$ after these operations and let $S_s$ be the prime support of $D_s$. These four sets are nonempty and pairwise disjoint, and the near rises counted by $b_0$ are disjoint from them. We have
$$
\begin{gathered}
T\ge b_0+\sum_s |S_s|,\qquad
\prod_{p\in S_1\cup S_2}p\left(\prod_{\ell\in S_3\cup S_4}\ell\right)^2
\le c_i c_j g^2<4Z,\\
\log C_s\le aL,\qquad
a=4\ \text{for full supports},\qquad a=82\ \text{for extreme supports}.
\end{gathered} \tag{2}
$$
Indeed the initial coefficients are at most $(4Z)^2$. Trimming 2 costs at most $(4Z)^2$. For the extreme supports the further cost at the pair is at most $Z^{78}$, and at $k$ it is at most $(4Z)^{99/2}$.

## 3. Six nonzero approximations

Put $\rho=W/Z=\Delta^2/(Y_iY_j)$, $\beta=1-\sqrt\rho$ and
$$
(\lambda_1,\lambda_2,\lambda_3,\lambda_4)=(Z\beta^2,Z\beta^2,\beta,1).
$$
The number $\sqrt\rho$ is irrational because two consecutive integers greater than one cannot have square product. Thus $\beta,\ Z\beta,\ Z\beta^2$ are irrational. Also $V_2-V_1=Z-W>0$ by expanding $X_h=Y_h-\Delta$. Consequently for all $s<t$,
$$
0<\left|\frac{V_s\lambda_t}{V_t\lambda_s}-1\right|
\le 1024 Z/M <\exp(-0.9x). \tag{3}
$$
For the upper bound use $|\sqrt{Y_iY_j}-m|\le2$, so $|n-\beta m|\le2$, $|X_h-\beta m|\le4$, and $|Y_h-m|\le2$. Since $\beta>1/(2Z)$ and $m\ge M/2$, the relative error for $X_h/(\beta m)$ is at most $16 Z/M$. For $m/Y_h$ it is at most $4/M$. Squaring the former ratio and multiplying by the latter gives $|V_s/(\lambda_s m)-1|\le128 Z/M$ in all four cases. Taking ratios proves (3).

## 4. A lower bound for each pair

We use [Matveev's estimate in Ddamulira and Luca, Theorem 3.5, p. 6](https://pure.mpg.de/rest/items/item_3181483_1/component/file_3181484/content#page=6). For a nonzero expression $\gamma_1^{b_1}\cdots\gamma_t^{b_t}-1$ in positive real algebraic numbers in a real field of degree $D$, with nonzero integer exponents of absolute value at most $B$, the logarithm of its absolute value exceeds
$$
-1.4\cdot30^{t+3}t^{9/2}D^2(1+\log D)(1+\log B)\prod A_j
$$
when $A_j\ge\max(Dh(\gamma_j),|\log\gamma_j|,0.16)$, where $h$ is absolute logarithmic height.

Fix a pair $s<t$ and put $r_0=|S_s|+|S_t|$. In (3) use the $r_0$ prime bases and one coefficient
$$
\gamma=\frac{C_s\lambda_t}{C_t\lambda_s}
$$
with exponent one. If it equals one we may omit it and use the larger bound below. The exponents have absolute values at most $4x$, since $D_s^{e_s}\le V_s\le 2MZ$. The field has degree at most two. We have
$$
h(\beta)\le\log 2+\tfrac12\log Z=L/2,\qquad
h(\gamma)\le (a+2)L.
$$
Indeed $h(C_s/C_t)\le\max(\log C_s,\log C_t)$ and the possible height costs for the $\lambda$ ratio come from $1,\beta,Z\beta,Z\beta^2$ or their inverses. Also $|\log\gamma|\le D h(\gamma)$. We can use $2\log p$ for primes and $A L$ for the coefficient, with $A=12$ for full supports or 168 for extreme supports. Combining with (3), writing $r=r_0$ in the following formulas, gives
$$
0.9x<K_r(1+\log(4x))L\prod_{p\in S_s\cup S_t}\log p,\qquad
K_r=1.4\cdot30^{r+4}(r+1)^{9/2}\cdot 4(1+\log2)\cdot 2^r A. \tag{4}
$$
For the pair $1,2$ in the full version one can replace $4(1+\log2)2^r A$ by **4**. Indeed $D=1$, the $\lambda$ ratio is one, the prime parameters are $\log p$ and the coefficient parameter is $4L$.

By (2) the product of prime logarithms in (4) is at most $(L/r)^r$. Four nonempty sets of total size at most six include at least two singletons. At total size four, in particular, sets 1 and 2 are singletons. Thus $r=2$ is available for each claim in (1). The three constants there round $K_2/(4\cdot0.9)$ upwards for the rational pair, any full pair and any extreme pair respectively. See [check.py](check.py).

## 5. More than six extremes

If the sum of the four sizes is at most $B\ge4$, the two smallest have sum at most
$$
d(B)=2\lfloor B/4\rfloor+\max(0,(B\bmod4)-2).
$$
Indeed if the smaller sizes are $a'\le b'$ then $a'+3b'\le B$. The bound is attained by distributing $B$ as evenly as possible. Consequently for fixed $B$, having at most $B$ extreme primes implies
$$
\log(4Z)\gg_B (x/\log x)^{1/(d(B)+1)}.
$$
The same conclusion holds if $T\le b_0+B$, using the full sets. For example $B=7$ gives exponent $1/4$ and $B=8,9,10$ give $1/5$.

More generally if $\log Z=O((\log x)^a)$ for a fixed real $a>1$, put $y=\log x$. For the extreme supports every pair satisfies
$$
|S_s|+|S_t|\ge\left(\frac1{a-1}-o(1)\right)\frac y{\log y}.
$$
Indeed (4) gives $y\le r\log(C y^a/r)+O(\log y+\log(r+1))$ with a fixed $C$. For any fixed $0<c<1/(a-1)$ and $r\le c y/\log y$ the main term increases with $r$ for large $y$ in this interval and is at most $(c(a-1)+o(1))y$. This is a contradiction. Adding disjoint pairs gives at least $(2/(a-1)-o(1))y/\log y$ extreme primes. At least three sets have at least half the pair lower bound.

These estimates concern counts of primes with specified changes. The bounds leave open the case of many such primes, and (1) leaves a wide range of $Z$ even for exactly eight changes.
