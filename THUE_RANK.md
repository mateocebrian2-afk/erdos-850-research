# Pairwise coprimality of the changes in prime exponents

Mateo Cebrián Fraile · Erdős #850 · Analytic consequence and computational application for review

For $1\le x<y$ write $X_i=x+i$, $Y_i=y+i$ for $0\le i\le2$. Assume each pair $X_i,Y_i$ has the same prime support $S_i$. Define
$$
e_i=\gcd_{p\in S_i}|v_p(Y_i)-v_p(X_i)|.
$$
Each $e_i$ is positive since $Y_i>X_i$. Equivalently $e_i$ is the greatest degree for which $Y_i/X_i$ is a perfect power in the positive rationals, allowing degree 1.

**Necessary condition.** The three integers $e_0,e_1,e_2$ are pairwise coprime. This has no divisibility, size, or support-count hypothesis beyond the original problem.

The degree-two case is the [earlier Størmer argument](PAIRWISE_SUPPORT_RANK.md). The odd-degree conclusion below follows from work of Bennett, Pink and Rábai. We apply it to force nonzero changes of exponent classes, including when some valuations decrease. This does not resolve the general problem.

## 1. Why no prime degree can occur twice

For any prime $r$, two ratios are rational $r$-th powers precisely when the exponent differences on each of two coordinates vanish modulo $r$. For $r=2$, this would give the same support and exponent parities for the product of those coordinates at both starts. That product, multiplied by 4 for adjacent coordinates, is one less than a square. The [pairwise Pell proof](PAIRWISE_SUPPORT_RANK.md) applies Størmer's uniqueness theorem and forces equal starts.

Let $r$ be odd. In fact for gap 1 or 2 and both lower entries at least 2, the odd-degree obstruction needs no support information. The lower bound holds here since 1 has empty support. Suppose both ratios are $r$-th powers for $i<j$. Extracting full $r$-th powers gives
$$
X_i=a u^r,\quad Y_i=a U^r,\qquad X_j=b v^r,\quad Y_j=b V^r .
$$
Here $a,b$ are positive $r$-th-power-free integers. If $a=b$, distinct positive $r$-th powers differ by at least 7. Otherwise interchange the columns if needed to place the smaller coefficient first. This gives two distinct solutions of
$$
|a u^r-b v^r|=j-i\le2 .
$$
The variables in each solution are coprime since their common divisor raised to $r$ divides the gap.

Use M. A. Bennett, I. Pink and Zs. Rábai, [*On the number of solutions of binomial Thue inequalities*](https://personal.math.ubc.ca/~bennett/BePiRa-PMD-2013.pdf), Publ. Math. Debrecen 83 (2013), 241–256, [DOI](https://doi.org/10.5486/PMD.2013.5754). We need both Theorem 1.4 and the case separation at the start of section 3.

* For $r=3$ the exceptional coefficient pairs in Theorem 1.4 are $(1,2),(1,3),(2,5)$ up to interchange. For each, one of the only two solutions to the inequality with bound 3 is $(1,1)$. This gives an entry 1 for the first two pairs and gap 3 for the last.
* For other odd primes, the only possible exceptions have $37\le r\le347$ and coefficients $(1,3)$ or $(2,5)$ up to interchange. The authors' deduction from Lemma 2.2 at the beginning of section 3 gives at most one solution with the variable of the smaller coefficient at least 2 for these degrees. With that variable equal to 1, the other variable must also be 1, again giving entry 1 or gap 3.

Thus neither exceptional list allows two solutions here. Importantly, the proof does not assume the authors' conjectured removal of their second list. For gap 1 alone see also [Bennett's 2001 theorem](https://personal.math.ubc.ca/~bennett/B-Crelle2.pdf). Applying this for every prime proves the necessary condition.

**Example of a consequence for unbounded parameters.** If the center ratio is $2^t$, each endpoint change has exponent gcd coprime to $t$. In [the endpoint branch of the dyadic extension](DYADIC_EXTENSION.md#3-a-common-divisor-for-the-endpoint-quotients), $2J\mid t$. Hence for **every** prime $r\mid 2J$, neither endpoint quotient can be an $r$-th power. In particular a quotient supported on a single prime $l$ would be $l^a$ with $\gcd(a,2J)=1$. At every odd prime $q$ of the other endpoint or center we would then have $\gcd(\operatorname{ord}_q l,2J)=1$ since $l^a=1\bmod q$.

## 2. Certifying an arbitrary fixed support triple

Fix a start $x$ and an odd prime $r$. At each position form a vector of changes modulo $r$ and the corresponding integer
$$
c_{ip}=(v_p(Y_i)-v_p(X_i))\bmod r,\quad 0\le c_{ip}<r,\qquad
B_i=\prod_{p\in S_i}p^{c_{ip}} .
$$
We now permit the other start on **either** side of $x$. Interchanging starts preserves the obstruction. For a different start at most one $B_i$ is 1.

Every prime in the union of supports divides the common displacement. For each $q\in S_j$, $j\ne i$, with $r\mid q-1$, we have $q\notin S_i$ and $Y_i/X_i=1\bmod q$. Consequently
$$
B_i^{(q-1)/r}=1\pmod q .
$$
Writing each $p^{(q-1)/r}$ as a power of one generator of the $r$ roots of unity yields a linear equation on $c_i$ over $\mathbb F_r$. Denote the resulting kernel dimension by $d_i(r)$. If two dimensions vanish, the support triple has a unique positive start. More generally the number of starts for the fixed supports is at most
$$
\min_{i<j}r^{d_i(r)+d_j(r)}
$$
because the projection to any two change vectors is injective by section 1.

For example at $x=10^{22}+5319$ the supports in increasing order are in the [log](thue_rank.log). With $r=3$ the endpoint matrices are
$$
\begin{pmatrix}
0&1&2\\1&0&2\\0&2&1\\2&0&1\\0&1&0
\end{pmatrix},\qquad
\begin{pmatrix}
1&1&1&1&2\\1&0&2&2&2\\1&2&0&2&1\\0&2&0&0&1\\0&1&1&2&2\\1&2&0&1&2
\end{pmatrix}.
$$
The row primes are respectively $(151,271,100670959,665131,1289839)$ and $(338341,14991901,1971463159,151,271,100670959)$. The generator uses the first base starting at 2 whose indicated power differs from 1. Both matrices have full column rank. The earlier quadratic test gives pair dimensions $(1,1,2)$, so does not by itself certify this example.

## 3. Coupling the three changes modulo the square of the degree

The ratio $R_i=Y_i/X_i$ equals $B_i$ times a rational $r$-th power. If $r$ belongs to $S_i$, the other two positions $j,k$ are units there. Since $R_j=1\bmod r$, binomial expansion gives $R_j^r=1\bmod r^2$. Euler's theorem gives $R_j^{r-1}=B_j^{r-1}\bmod r^2$. Thus the common displacement must satisfy
$$
y-x\equiv X_j(B_j^{1-r}-1)\equiv X_k(B_k^{1-r}-1)\pmod{r^2}.
$$
If the resulting $Y_i$ is nonzero modulo $r^2$, its valuation is exactly 1 and we require $v_r(X_i)+c_{ir}=1\bmod r$. If zero, we leave the higher valuation unrestricted.

When $r$ is absent from all supports, require a common $y\bmod r^2$ for which each $y+i$ lies in $X_i B_i$ times the subgroup of unit $r$-th powers. This is equivalent to equality of the $(r-1)$-st powers with those of $X_iB_i$, since the unit group is cyclic of order $r(r-1)$.

Finally, at each external prime $q\equiv1\bmod r$ require a common $y\bmod q$ with the corresponding three coset memberships. The same three $B_i$ must work throughout. Residues of $y$ at distinct moduli are allowed to vary. Reject only if every triple with at most one trivial change fails.

## 4. Reproducible comparison

The [program](thue_rank.py) first applies the earlier [lifted quadratic test](legendre_rank_check.py). On the remaining starts it tests ranks for $r=3,5,7,11,13$. It then tries section 3 for $r=3,5,7$ in that order, using external primes below 200. If $r^{d_0+d_1+d_2}>3000$ that enumeration is skipped. A skipped test never excludes a start.

Among $1\le x\le100000$ with at least two distinct primes in each entry, the first successful tests give

| Test | Starts |
|---|---:|
| Eligible | 72,189 |
| Earlier lifted quadratic test | 65,911 |
| Odd-degree rank alone | 250 |
| Common shift modulo $r^2$ after rank | 1,217 |
| Further external primes | 3,157 |
| Left by this combination | 1,654 |

Thus **4,624 of 6,278** starts left by the quadratic test are certified, giving **70,535 of 72,189** overall. These are method comparisons on an already searched interval. The test also certifies $10^{22}+248$, $10^{22}+770$ and $10^{22}+5319$ individually without a partner bound. The first uses $r=3$ and modulus 9, the second also uses external primes through 43, and the third needs the cubic ranks alone. No interval ending at those examples is asserted.

For every new exclusion the [second checker](audit_thue.py) verifies the supplied supports by trial division, enumerates changes without matrix elimination and, when needed, lists unit powers directly and intersects sets of possible starts. This rechecks the odd-degree witnesses, using the same theorem and input supports. It does not independently audit the quadratic baseline.

~~~bash
set -eo pipefail
python3 thue_rank.py | diff -u thue_rank.log -
~~~

Run from the repository root with Python 3.10+ and assertions enabled. Developed with OpenAI ChatGPT (GPT-6, Codex). Independent mathematical review and priority assessment are pending.
