# B. A bound for the product at any two positions

Use [the notation of Part A](README.md) with $M>N\ge3$. Fix any $i<j$ and let $k$ be the remaining position. Put $Z=F_iF_j$. No ceiling on the multiplicities is assumed. The proof uses the rational logarithm method of [CUBIC_SPACING.md](../CUBIC_SPACING.md) and a second approximation of degree two coming from the omitted position.

## B1. The identities

Set $\Delta=M-N$, $g_h=\gcd(X_h,Y_h)$, $a_h=X_h/g_h$, $b_h=Y_h/g_h$, $c_h=g_h/\gcd(g_h,b_h)$. By comparing exponents,
$$
 c_h Y_h=F_h g_h^2,\qquad c_h a_h^2=F_h X_h^2/Y_h,\qquad \operatorname{rad}(a_h)\mid c_h .
$$
For the last assertion a prime of $a_h$ decreases, so it divides $g_h$ by matching supports and is absent from $b_h$. Also $\operatorname{rad}(a_h b_h)\mid g_h$.

The integer $t=2\Delta/(g_i g_j g_k)$ is positive by the common-gap argument of A1. Thus
$$
 W=t^2 g_k^2 c_i c_j=4Z\frac{\Delta^2}{Y_iY_j}<4Z .
$$
The positive integers $A=F_jc_i a_i^2$ and $B=F_i c_j a_j^2$ satisfy
$$
 B-A=(j-i)Z\left(1-\frac{\Delta^2}{Y_iY_j}\right).
$$
Indeed $X_h^2/Y_h=Y_h-2\Delta+\Delta^2/Y_h$. The bracket is positive and at most $1-\Delta^2/(M+1)^2<2(N+1)/(M+1)$. Consequently
$$
 1\le B-A<8ZN/M,\qquad M<8ZN .
$$
Also $A\ge Z(N-1)^2/(M+1)> ZN^2/(3M)$, and the same lower bound holds for $B$.

## B2. A numerical consequence

**Update.** The [later computer-assisted proof](../quadratic-gap/README.md) strengthens this section to $Z>2^{24}=16\,777\,216$ under the same hypothesis $M\ge2^{64}$. See the public reviews of the [original result](https://erdosproblemaday.com/submission/nhh6cb) and the [stronger bound](https://erdosproblemaday.com/submission/8pta01). We retain the elementary proof below because it gives a shorter independent bound.

**If $M\ge2^{64}$ then $Z>315$.** Suppose $Z\le315$. At each $h=i,j$ there is a prime that decreases. Otherwise $a_h=1$, and $4Z>c_h\ge X_h^2/Y_h>N^2/(3M)$ gives $M<768Z^3$, impossible. At $k$ some prime decreases as well, since $g_k<2\sqrt Z$ but $X_k\ge N-1>M/(8Z)-1$. Some prime increases there because $Y_k>X_k$.

The three decreasing primes are distinct. Only 2 can repeat and one even lower endpoint has valuation 1. If the increasing prime at $k$ is distinct from all three, then
$$
 W\ge g_k^2 c_i c_j\ge (2\cdot3)^2\cdot5\cdot7=1260,
$$
contradicting $W<4Z$. We are left with an increase of 2 at $k$ and a decrease of 2 at the opposite endpoint, denoted $h$ (the other index of the chosen pair is $l$). Now $g_k$ has at least two primes and cannot have three since $30^2\cdot2\cdot3>1260$. Write its primes as $2,p$. The 2-adic valuation of $X_k$ is 1, hence $X_k=2p^a$ with $a\ge1$. The odd prime $p$ decreases there. If another odd prime decreases at $h$, then $W\ge(2\cdot3)^2\cdot2\cdot5\cdot7$, again impossible.

So $a_h$ is a power of 2 and $X_h=2(p^a\pm1)$. We have $(2p)^2\cdot2\cdot3<1260$ and $36 c_h\cdot3<1260$, giving $p\le7$ and $c_h<12$. It follows that
$$
 a_h\le2^{\nu_2(X_h)}\le2(p+1)a\le16\log_2 M .
$$
For odd $a$, factor out $p\pm1$ with odd cofactor. For even $a$, the plus sign gives valuation 1 in $p^a+1$. For the minus sign, repeated squaring gives $\nu_2(p^a-1)=\nu_2(p-1)+\nu_2(p+1)+\nu_2(a)-1$, and one of the first two valuations is 1. In contrast
$$
 a_h^2>N^2/(3M c_h)>M/(192 Z^2 c_h)>M/(48\cdot315)^2.
$$
This contradicts the preceding bound at $2^{64}$ and above, since $\sqrt M/\log_2 M$ is increasing there.

## B3. Two ways to bound the height

Write $P_r$ for the product of the first $r$ primes, with $P_0=1$, and use natural logarithms. Define
$$
 L=\tfrac13\log(4Z),\quad H=\log(16 Z^2),\quad
 C=10H\max_{P_r^3<4Z}30^{r+4}(r+1)^5(2L/r)^r,\quad T=C+\log(64Z)
$$
with the last factor in the maximum taken as 1 for $r=0$. We claim
$$
 \boxed{\log M<2T\log(12T).}
$$

Let $U=\operatorname{rad}(a_i a_j)$ and $V=\operatorname{rad}(a_k b_k)$. Since $UV^2\le c_i c_j g_k^2\le W<4Z$, we have $\log\min(U,V)<L$. Use the following form corresponding to the smaller radical.

* For $U$, use $\Lambda=A/B-1$. Monotonicity gives $0<|\Lambda|<1-(X_i/X_j)^2<4/N$ since $X_j\ge N$. Its product expression is
$$
 1+\Lambda=\frac{F_j c_i}{F_i c_j}(a_i/a_j)^2.
$$
The rational coefficient has logarithmic height at most $\log(4Z^2)$. Expand only the ratio of the $a$'s into primes.
* For $V$, set $\alpha=1-\sqrt{W/(4Z)}$ and use $1+\Lambda=(a_k/b_k)/\alpha$. The integer $Y_iY_j$ is not a square, being a product of consecutive integers or $M^2-1$. Hence $\alpha$ is irrational and $\Lambda\ne0$. Also $\alpha>1/(8Z)$, and
$$
 |X_k/Y_k-\alpha|
 =\frac{\Delta |Y_k-\sqrt{Y_iY_j}|}{Y_k\sqrt{Y_iY_j}}
 <\frac{2\Delta}{(M-1)^2}<\frac2M .
$$
Write $W/(4Z)=u/v$ reduced. The primitive quadratic $vX^2-2vX+v-u$ gives $2h(1/\alpha)=2h(\alpha)=\log(v(1+\sqrt{u/v}))<\log(8Z)$. Expand only $a_k/b_k$ into primes.

In either case $0<|\Lambda|<64 Z/M$ by B1. We use [Matveev's real-field estimate as stated in Theorem 2 of INTEGERS 13 (2013), A33](https://math.colgate.edu/~integers/n33/n33.pdf#page=3). For $m$ positive algebraic factors in a real field of degree $D$, nonzero integer exponents bounded in absolute value by $B_0$, and their product with these exponents equal to $1+\Lambda\ne1$, the bound is
$$
 -\log|\Lambda|<1.4\cdot30^{m+3}m^{4.5}D^2(1+\log D)(1+\log B_0)\prod H_l ,
$$
where $H_l\ge\max(Dh(\gamma_l),|\log\gamma_l|,0.16)$ for factor $\gamma_l$.

Here $D\le2$, and $1.4D^2(1+\log D)<10$. Omit trivial factors. With $r$ primes used there are at most $r+1$ factors, $P_r^3<4Z$ and the sum of their prime logarithms is at most $L$. Take $2\log p$ for each prime and $H$ for the single extra coefficient if present, with the rational form taken over degree one. The prime heights have product at most $(2L/r)^r$. All exponents are bounded by $4\log M$ because $2\log_2(M+1)<4\log M$ for $M\ge4$. Hence for $x=\log M$,
$$
 x<\log(64Z)+C(1+\log(4x))< T\log(12x).
$$
The function $x/\log(12x)$ increases for $x\ge1$. At $x=2T\log(12T)$ it exceeds $T$ since $2\log(12T)<12T$. This proves the claim.

Finally $P_r\ge(r+1)!$ gives $r=O(L/\log L)$ as $Z$ grows. Then $r\log(2L/r)=O(L\log\log L/\log L)$ uniformly by monotonicity on this range. Thus the explicit upper bound on $\log M$ is $Z^{o(1)}$, which proves the assertion for every fixed power of $\log M$.

Each prime contributes to at most one $F_h$, because at one of two even upper endpoints the 2-adic valuation is 1. After deleting any one prime from the product of all three $F_h$, the result is at least the product at two untouched positions. The prime may depend on the match.

[Finite checks](check_pair.py) test identities and inequalities from B1, including on matched pairs without requiring a matching third position. They are consistency checks only. B2 and B3 are analytic arguments.
