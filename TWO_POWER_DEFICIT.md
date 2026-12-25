# If both ratios are pure powers, what can miss 4v?

25 December 2026 · Erdős #850 · Proposed corollaries for review

Use the notation of [ODD_DESCENT.md](ODD_DESCENT.md). Suppose two positions have ratios
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,
$$
and let $v=\nu_p(X_j)$, $w=\nu_q(X_i)$. Here $p,q$ are distinct. Only 2 could divide both lower entries, and at two even endpoints exactly one entry has valuation 1 in each triple, so the two valuations cannot both increase.

**Proposed results.** Both inequalities $a\ge4v$, $b\ge4w$ hold for adjacent positions and for even endpoints. If $a<4v$ then necessarily the two positions are odd endpoints,
$$
 v\ge11,\quad p\ge11,\quad q\equiv1\pmod8,\qquad
 b=r=\operatorname{ord}_{p}(q)\ge5,\quad b\text{ odd},\qquad
 \nu_p(q^r-1)=v.
$$
In particular $b$ divides $(p-1)/2$ and $q$ has the same order modulo $p$ and $p^v$. These conclusions can also be used with the roles exchanged. No sufficiency is claimed.

## 1. The endpoint at 2

The adjacent and even-endpoint cases with $p$ odd follow from [UNIT_GAP.md](UNIT_GAP.md). Suppose the endpoints are even, $p=2$ and $a<4v$. Section 6 of [ODD_DESCENT.md](ODD_DESCENT.md) gives $v\ge41$, while the unit-distance proof yields $a=4v-s$ with $1\le s\le4$. We have $q$ odd and $b\ge4w\ge4$. Since $X_i$ has valuation one at 2,
$$
 \nu_2(q^b-1)=v-1
$$
by $X_i(U-1)=X_j(R-1)$. Also
$$
 |U/R-1| < 2/X_i \le 2/(2^v-2)<2^{2-v},\qquad U<2^{4v}.
$$

If $b$ is odd, $2^{v-1}\mid q-1$ by factoring the difference of powers. For even $b$, repeated difference of squares gives
$$
 v-1=\nu_2(q-1)+\nu_2(q+1)+\nu_2(b)-1.
$$
Indeed higher factors $q^{2^t}+1$ with $t\ge1$ have valuation one, and an odd exponent contributes an odd geometric sum. Exactly one of $q-1,q+1$ has valuation one. Thus in either case $q\ge2^{v-1}/b-1>2^{v-2}/b$ since $b<4v$.

For $5\le b\le7$ this gives $q>2^{v-5}$, so $q^b>2^{4v}$. For $b\ge8$ it gives $\log_2 q>v-4-\log_2 v>v/2$ for $v\ge41$, again impossible.

Consequently $b=4$, and $q=t2^{v-3}\pm1$ with $t$ a positive odd integer. Since $q<2^v$, $t\le8$. The fourth-power difference on $[0,8]$ is bounded by 2048 times the input difference. Hence
$$
 |t^4-2^{12-s}|\le2048\cdot2^{3-v}+4096\cdot2^{2-v}<1.
$$
This forces an odd fourth power to equal an even integer. Thus a pair of pure ratios at even endpoints satisfies both full bounds.

## 2. A short list of possible orders at odd endpoints

Now $a<4v$ implies $v\ge11$ by $10a>39v$, and $p,q$ are odd. Again $X_i(U-1)=X_j(R-1)$ gives $\nu_p(q^b-1)=v$, since $p\nmid X_i$. We have $q^b<p^{4v}$: indeed $R\le p^{4v-1}$ and $U/R<1+2/X_i<3$ since $X_i>1$.

Write $b=kr$ with $r=\operatorname{ord}_p(q)$. The binomial expansion at an odd prime gives
$$
 v=\nu_p(q^r-1)+\nu_p(k).
$$
Raising to a power coprime to $p$ preserves the valuation of the difference from 1, and raising to $p$ increases it by one. Therefore
$$
 p^v\le k(q^r-1)< k p^{4v/k}.
$$

If $k\ge5$, then $k\le b<4v\log p/\log3$. The function $z p^{4v/z}$ decreases on this interval because $\log 3>1$ for natural logarithms. Its maximum there is at most $5p^{4v/5}<p^v$ since $p^{v/5}>5$. Thus $k\le4$. For $k=4$, $p\nmid k$ and $q^r\equiv1\pmod{p^v}$ despite $1<q^r<p^v$. This leaves $k\le3$.

If $r$ is even then $q^{r/2}\equiv-1\pmod{p^{v-\nu_p(k)}}$, because the other factor $q^{r/2}-1$ is a unit at $p$. As $q$ is odd,
$$
 2p^{v-\nu_p(k)}-1\le q^{r/2}<p^{2v/k}.
$$
For $k=2$ the lower bound is $2p^v-1$. For $k=3$ it is at least $2p^{v-1}-1$. Both contradict the upper bound. So an even $r$ requires $k=1$.

Since $b\ge4$ by $10b>39w$, neither $r=1$ nor $r=2$ is possible. Now $r\mid p-1$ gives $p\ge5$, so $p\nmid k$ and the order lifts unchanged to $p^v$.

## 3. Excluding squares and the order multiplier three

Write $Q=p^v$, $D=p^{4v-a}$, $R=Q^4/D$, $X_j=mQ$, $X_i=mQ-2e$ with $e=\pm1$. As in [the odd-endpoint descent](ODD_DESCENT.md), we have $Q\ge5^{11}>10^7$, $m$ odd, $D\equiv1\pmod8$ and $D\mid Q/p$. Since $p\ge5$, $D$ cannot be 9, so $D\ge17$. We use
$$
 mQ(U-R)=2e(U-1),\qquad
 |U/R-1|<\frac{2}{mQ-2}\le\frac{2}{Q-2}. \tag{1}
$$

**Squares.** If $b$ is even then $U=V^2$ and $V\equiv\pm1\pmod Q$ since $p$ is odd and $Q\mid U-1$. Choosing the sign of the square root, write $U=(1+tQ)^2$ for a nonzero signed integer $t$ with $p\nmid t$ because $\nu_p(U-1)=v$. Set $B=Q^2/D$. From (1),
$$
 |t|/Q\le \sqrt{(1+2/(Q-2))/17}+Q^{-2}<0.243.
$$
Since $Q^3\mid R$, divide the first equation in (1) by $Q$ and invert $U-R$ modulo $Q^2$ to obtain
$$
 m\equiv 2e(2t+t^2Q)(1-2tQ)
 \equiv e(4t-6t^2Q)\pmod{Q^2}. \tag{2}
$$
In particular $m-4et$ is an odd multiple of $Q$, so $m\ge Q-4|t|>Q/50$. Now the integer $l=t^2-B$ satisfies
$$
 |l|\le |U-R|/Q^2+2|t|/Q+Q^{-2}
 <\frac{2B}{mQ-2}+0.486+Q^{-2}<7.
$$
As $Q\mid B$, we may replace $t^2$ by $l$ in (2). The representative $e(4t-6lQ)$ is even and has absolute value below $43Q$. Hence $m$ differs from it by a nonzero multiple of $Q^2$, so $m\ge Q^2-43Q>Q^2/2$. Substituting this into the same estimate gives $|l|<1$. But $t^2=B$ would force $p\mid t$. This excludes every even $b$, including the multiplier $k=2$.

**Cubes with $k=3$.** Here $q^r=1+tQ$ with $t>0$ and $p\nmid t$. Put $M=Q/D$, divisible by $p$. Then $U=(1+tQ)^3$ and $R=MQ^3$. By (1), $t^3<2M<2Q$, so
$$
 |t^3-M|<\frac{2M}{Q-2}+\frac{3t^2}{Q}+\frac{3t}{Q^2}+Q^{-3}<1,
$$
using $M\le Q/17$, $t<(2Q)^{1/3}$ and $Q>10^7$. Again equality would force $p\mid t$.

Thus $b=r$ is odd and at least 5. It divides $(p-1)/2$, hence $p\ge11$. Finally $U\equiv1\pmod8$ by the endpoint condition, so $q\equiv1\pmod8$ because $b$ is odd. If both exponents fall short at once, both bases must be 1 modulo 8 and both exponents must be odd.

This restricts the remaining odd-endpoint case. It does not exclude both ratios when both exponents are already large. The argument was developed with OpenAI ChatGPT (Codex, GPT-6) and awaits independent mathematical review.
