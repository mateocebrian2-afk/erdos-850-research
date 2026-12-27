# Counting by the common gap and the primes of decreasing multiplicity

26 December 2026 · Erdős #850 · Proposed analytic estimate for review

Write $A_3(X,X)$ for the number of ordered pairs of distinct positive starts up to $X$ that have the same prime supports at corresponding positions $0,1,2$. We obtain
$$
\boxed{A_3(X,X)\le X^{1/4+o(1)}.}
$$
This strengthens the $5/19$ exponent in [VALUATION_COUNT.md](VALUATION_COUNT.md). It does not rule out isolated pairs. The new input is that the normalized gap and the set of primes with a decrease determine the two triples up to a subpolynomial number of choices. We combine this with the earlier method of selecting prime powers.

## 1. Recording the gap

By symmetry and dyadic subdivision, take $m<n$, $X/2<n\le X$. Use $m_i=m+i,n_i=n+i$ for $0\le i\le2$. Put
$$
g_i=\gcd(m_i,n_i),\quad a_i=m_i/g_i,\quad b_i=n_i/g_i,\quad
U=a_0a_1a_2,\qquad t=\frac{2(n-m)}{g_0g_1g_2}.
$$
As in [COMMON_GAP.md](COMMON_GAP.md), $t$ is a positive integer. Recording $t$ and $\operatorname{rad}(U)$ leaves $X^{o(1)}$ choices of the pair. Indeed there are $X^{o(1)}$ possibilities for the three $a_i$, by the prescribed-support estimate in [Section 2 of the earlier note](VALUATION_COUNT.md). Next
$$
2b_0a_1a_2=2U+t(m+1)(m+2).
$$
Every prime of $b_0$ divides $m$ by matching and hence divides $2(U+t)$. This nonzero integer is polynomially bounded in $X$, so $b_0$ likewise has just $X^{o(1)}$ possibilities. The same identity determines $m$ uniquely by monotonicity and $n=b_0m/a_0$ follows. This argument only needs one endpoint.

## 2. Reductions and notation

Fix $1/4<E<13/50$. In the dyadic block all logarithms below are to base $X$. Write $w=\log_X p$ at an occurrence of $p$ and $r=\nu_p(n_i),s=\nu_p(m_i)$, so $r$ refers to the larger member. Sum over occurrences, counting 2 separately if it occurs twice. Set
$$
R_i=\sum_{p\mid n_i}w,\quad R=\sum_iR_i,\quad
G=\sum_{i,p}\min(r,s)w\le1+o(1),\quad L=\sum_{s>r}w.
$$
We will discard sets of size at most $X^{E+o(1)}$. If $1-G+L\le E$ we can do so by Section 1 since $t\operatorname{rad}(U)\le2X^{1-G+L}$ and there are $O(Z\log(2Z))$ ordered pairs of positive integers with product at most $Z$.

We use the following two facts proved in Sections 2, 4 and 6 of [VALUATION_COUNT.md](VALUATION_COUNT.md).

* We can discard pairs for which $R_i\le E$ or for which the weight at position $i$ on a fixed reduced slope $r:s$ exceeds $x_i=R_i-E$. Indeed the reduced ratio $n_i^b/m_i^a$ removes the slope $a:b$ and its remaining support determines the match up to $X^{o(1)}$ possibilities, with the equal-power exceptions handled there. We may assume this bound for **all** slopes by first discarding $R_i\le E+\eta$ for a fixed arbitrarily small $\eta>0$ at cost $X^{E+\eta+o(1)}$. A slope with either reduced coordinate above $3/\eta$ then has weight below $\eta$ by the entry sizes. All further costs are $X^{E+o(1)}$, and we let $\eta$ tend to zero in the final bound.
* For any chosen occurrences, let $c'$ be their total weight and $z'$ their total excess $\sum(r-1)w$. A selection with $c'\le E+o(1)$ and $z'\ge1-E-o(1)$ suffices. Indeed one records the selected primes and lifted powers, and the Chinese remainder theorem bounds the cost exponent by $\max(c',1-z')+o(1)$. Once $n$ is known the prescribed supports leave just $X^{o(1)}$ partners. The same test applies to the smaller member with $s$ in place of $r$ and the target excess $v-E$ in place of $1-E$, where $v=\log_X m$. To see this, subdivide $m$ into dyadic intervals before recording the selected primes. The residue class for $m$ then leaves $O(1+X^{v-c'-z'})$ choices, and each $m$ has $X^{o(1)}$ partners up to $X$.

For clarity, inequalities for weights below are written up to $o(1)$ from the heights $\log_X n_i=1+o(1)$ and $G\le1+o(1)$. More precisely, fix a tolerance $\tau>0$ and allow a cost $E+\tau$ and a target excess reduced by $\tau$, at counting exponent $E+\tau+o(1)$. If this failed in arbitrarily large blocks, we could take a sequence of putative exceptions without such a selection, pass to limits of the bounded totals and the finitely many weights above each fixed positive cutoff, and apply the following inequalities. All threshold contradictions are strict for the stated open range of $E$. A prefix reaching its target only up to $o(1)$ is sufficient.

Write
$$
A=1-E,\qquad B=1-3E,\qquad \delta=1-R.
$$
Then $\sum_i x_i=B-\delta$ and the weight of all occurrences with $r,s\ge2$ is at most $G-R\le\delta$. In particular for each $h\ge2$ the total weight $W_h$ with $r=h$ is at most $B$, since the terms with $s=1$ are charged to the slope allowance $x_i$ at each position. The new inequality $1-G+L>E$ gives
$$
W_1\ge L-(G-R)>E+R-1. \tag{1}
$$
We also use $\sum(r-1)w=3-R$ and at position $i$ the corresponding total is $1-R_i=A-x_i$.

## 3. When the powers of degree at least five suffice

Write $c$ for the weight with $r\ge5$ and $Z$ for its excess. Suppose first $Z\ge A$. Call an occurrence with $r\ge5$ large in this section if
$$
w>\alpha=E-A/4.
$$
We show that either a selection already works or the total large weight is at most $E$. In the latter case start with all large occurrences and add the rest with $r\ge5$ until reaching excess $A$. Just before the last addition the weight is below $A/4$, so the cost is at most $A/4+\alpha=E$.

To prove the assertion, put all large occurrences with $s\ge2$ in separate singletons. Group the remaining large occurrences by position, so each group has $s=1$. The sum of one chosen weight per group, including the singletons, is at most $(B-\delta)+\delta=B<E$. If there are three or more groups, choose one from each of three. Their excess exceeds $12\alpha>A$.

There are therefore at most two groups left to consider. No group at one position can contain three large occurrences, since $12\alpha>A$. A two-element group of equal degree is charged in full to $x_i$ by the slope bound. A two-element group of unequal degrees has total weight at most $A/5$. Indeed the degree at least six contributes at least five times its weight to the excess, while for the other the fourfold contribution is supplemented by $x_i$ at least its weight.

If there are no unequal-degree groups, the full large weight is at most $B$. Two unequal-degree groups are handled by taking one group in full and the lighter member of the other, at cost at most $3A/10<E$ and excess above $12\alpha$. If there is exactly one unequal-degree group and another two-element group of equal degree, take that latter group and one member of the former, at cost at most $B$ and again with sufficient excess. In the remaining case, if the full weight exceeds $E$, there must be another singleton of weight above $E-A/5$. Take the larger weight of the unequal-degree group and this singleton, of combined weight $w$. Then
$$
 E-A/10<w\le B<E.
$$
The lower bound follows because the omitted member weighs at most $A/10$. In particular $w>7/40$. At a position $k$ unused by the two chosen occurrences we have $x_k\le B-w$ by the same accounting using the slope allowances and $G-R$. Thus every occurrence there fits individually within the remaining budget $E-w$. Here $R_k\le E+B-w<13/40$, so the excess there from degrees at least three is at least $1-2R_k>7/20$. The shortfall, if positive, is at most $A-4w<E-w$ and below $1/20$. If a single such occurrence supplies the shortfall, take it. Otherwise a prefix reaching it has excess less than twice the shortfall and hence weight less than the shortfall. This completes the high-degree case.

## 4. Using the fourth powers

Suppose now $Z=A-d$ with $d>0$. Put $C_h=B-W_h$ for $h=2,3,4$. The excess equation and (1) imply
$$
\begin{aligned}
W_2+2W_3+3W_4&=1+E+\delta+d,\\
C_2+2C_3+3C_4&=5-19E-\delta-d,\\
E-c&\ge 12E-3+\delta+d+C_3+2C_4. \tag{2}
\end{aligned}
$$
For the last line use $c\le A-W_2-W_3-W_4$ and the first line.

Start with all occurrences of degree at least five. We need an extra weight $d/3$ among the fourth powers, with room $E-c>d$. If the fourth powers of individual weight at most $E-c$ have total at least $d/3$, we are done. Either one of them suffices or a prefix reaches the target with weight less than $2d/3$.

Call the other fourth powers heavy. Each has $s=1$ because $E-c>\delta$. Let $W$ be their combined weight and $I$ the set of positions they occupy. We may assume
$$
 B-C_4-d/3<W\le B-C_4.
$$
In particular $I$ is nonempty since $W_4\ge(10E-2)/3+d/3$ by the first line of (2). The sum of $x_i$ over $I$ is at least $W$ by the slope bound. For each fixed $h\ge2$ the weight of degree $h$ outside $I$ is therefore at most $(B-\delta-W)+\delta=B-W$.

### 4.1. At most two positions contain heavy fourth powers

Put $b=E-W>0$. We will show that the excess $Z_{\rm out}$ from degrees at least five outside $I$ is at least $9b$. If so, begin again with just the heavy fourth powers. They supply $3W$ and require at most $3b$ additional excess because $3E>A$. If the degree 5 or the degree 6 terms outside $I$ supply this, their cost separately is at most $B-W<b$. Otherwise the terms of degree at least 7 outside $I$ supply at least $3b$. Each individually fits because each degree costs at most $B-W$. If none by itself supplies $3b$, a prefix reaching $3b$ costs at most $6b/6=b$.

To prove the assertion, the weights inside $I$ at degrees 2 and 3 are at least $W-C_2,W-C_3$, respectively. Subtract the excesses of these terms and of the heavy fourth powers from the total inside $I$. This yields
$$
 Z-Z_{\rm out}\le |I|A-7W+C_2+2C_3.
$$
Use $Z=A-d$, the second line of (2) and $W>B-C_4-d/3$ to obtain
$$
Z_{\rm out}-9b\ge 10-37E+(2-|I|)A-13C_4-16d/3+\delta.
$$
With at least two heavy occurrences, $B-C_4\ge W>2(E-c)$, so $5C_4+2d<7-27E$ by (2). Consequently the right side is at least
$$
10-37E-\tfrac83(7-27E)>0.
$$
With just one heavy occurrence we have $3C_4+d<4-15E$ from $W>E-c$. Now $|I|=1$, and the right side is at least
$$
10-37E+A-\tfrac{16}3(4-15E)>0.
$$

### 4.2. All three positions contain heavy fourth powers

We change to the **smaller** member. Let $U'$ denote the total weight of the occurrences with $s\ge2$ and let $Z'$ be their total excess on that side. Set $q=E-c$. The following bounds hold:
$$
Z'=3v-R+o(1),\qquad Z'\ge U'\ge L>E+G-1\ge E+R-1>R-3E.
$$
Hence $2Z'/3\ge v-E$ up to the negligible height errors. If $U'\le E$ we can take all those occurrences.

Suppose $y=U'-E>0$. Since an occurrence counted by $U'$ either has $r=1$ or is charged to $G-R$, we have
$$
U'\le W_1+G-R\le1-c-W_2-W_3-W_4
\le3-10E-c,
$$
where the last step uses $W_2+W_3+W_4\ge 10E-2$ from (2). Thus $y\le q$ since $E>1/4$. Each $x_i$ exceeds $q$ because every position holds a heavy fourth power. Also $4c\le Z<A$. We have shown
$$
0<y\le q<B/3<E/3,\qquad q>E-A/4>E/4.
$$
In particular every individual weight satisfies
$$
 w\le x_i\le B-2q\le\min(E/2,E-2y).
$$

We must remove weight at least $y$ while retaining sufficient excess. Three disjoint groups of weight at least $y$ suffice, by removing the one of smallest excess and retaining at least $2Z'/3$.

* If $y\le E/4$, form two groups successively, each a single weight at least $y$ if available, or a prefix reaching $y$ of weight below $2y$. Each costs at most $E/2$, leaving at least $y$ for a third group.
* If $y>E/4$ and some weight is at least $y$, use it as the first group. At least $3y$ remains since that weight is at most $E-2y$. If another singleton of weight at least $y$ exists, the two together leave at least $5y-E>y$. Otherwise form a second group of weight below $2y$, leaving at least $y$.
* Finally suppose $y>E/4$ and all individual weights are below $y$. Merge any two groups whose combined weight is below $y$, starting from singletons, until no further merge is possible. Each resulting group weighs less than $y$, and there are at least five because $U'=E+y>4y$. Any two groups cover weight at least $y$. Remove the two of least excess. This retains at least $3Z'/5$, which suffices since $Z'\ge U'>5E/4>5(R-3E)/4$ implies $3Z'/5\ge (Z'+R-3E)/3=v-E$ up to negligible errors.

In every case the remaining selection has cost at most $E$ and meets the target on its chosen side. Summing dyadically, letting $\eta,\tau$ tend to zero and taking $E$ down to $1/4$ proves the estimate.

## 5. Checks and limitations

[Exact checks](check_common_gap.py) · [Output](check_common_gap.log). The checks verify algebra, threshold comparisons, the gap identities and small examples. The counting reductions and the selection argument are analytic. No earlier numerical exclusion or abc bound is used here. Both members must be bounded by $X$. For only one bounded member see [the previous note](VALUATION_COUNT.md).

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
