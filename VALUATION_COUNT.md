# Counting matching prime supports by removing a group of valuations

26 December 2026 · Erdős #850 · Proposed proofs for review

For positive integers $n\ne m$ call $(n,m)$ a match of length $k$ if
$$
\operatorname{rad}(n+i)=\operatorname{rad}(m+i)
\quad(0\le i<k).
$$
Here $k\ge2$ is fixed, $\operatorname{rad}(1)=1$, and the count is of ordered pairs. Define
$$
A_k(X,Y)=\#\{(n,m)\text{ matching}: n\le X,\ m\le Y\}.
$$
Allow $Y=\infty$. All logarithms are natural.

## 1. Results

**Theorem 1.** There is an absolute $c>0$ such that
$$
\boxed{A_k(X,\infty)\ll X\exp\left(-c(\log X)^{1/3}(\log\log X)^{2/3}\right).}
$$
This already holds for length two. For every fixed $D>0$ it implies $A_k(X,\infty)=o(X/(\log X)^D)$. In particular the sum of $(\log(2n))^D/n$ over all ordered matches converges, by a dyadic decomposition. This strengthens the [earlier logarithmic saving for length three](SPLIT_DENSITY.md) without a cutoff on the second member.

**Theorem 2.** With both members bounded we obtain
$$
\boxed{ A_k(X,X)\le X^{1/k-1/(8k(k-1))+o(1)}. }
$$
For lengths two and three, [Theorem 4](#6-a-stronger-bound-by-the-chinese-remainder-theorem) improves the exponents further to **$3/8$ and $5/19$** respectively. For comparison, [N. Lebowitz-Lockard, *On pairs of consecutive sequences with the same radicals*, Theorems 6 and 9](https://arxiv.org/pdf/2507.09899#page=2) gives $1/k+o(1)$ in this range. We require equality at each corresponding position throughout. The separate product-radical question in Section 4 of that paper has a different hypothesis.

**Theorem 3.** For every fixed $A\ge1$ there is $\delta_A>0$ such that $A_k(X,X^A)\le X^{1-\delta_A+o(1)}$. Section 5 gives examples and also covers real $A$. For three positions we obtain
$$
A_3(X,X^2)\le X^{16/27+o(1)},\qquad A_3(X,X^3)\le X^{4/5+o(1)}.
$$

These results use no abc estimate and no finite exclusion of small starts. Section 7 provides a further estimate in terms of the normalized difference. The existence of a single match of length three is not decided by these bounds. There are infinitely many matches of length two, for example $n=2^j-2$, $m=2^j n$ with $j\ge2$, since $m+1=(n+1)^2$.

## 2. Three counting facts

**Fixed support.** For fixed $n$, put $w=\omega(n(n+1))$, the number of distinct primes in the product. There are at most $2^w$ possible partners, without any bound on $m$. In fact $4m(m+1)=(2m+1)^2-1$ has a fixed support, including 2. At every prime of this support give $D$ exponent 1 for an odd valuation and 2 for an even valuation. Then $4m(m+1)=D z^2$, and every prime of $z$ divides $D$. For fixed $D$, [Størmer's theorem, as stated by M. Klazar, Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf) gives at most one such positive solution of $(2m+1)^2-Dz^2=1$. The argument also works with the two members interchanged.

**Integers on a prescribed set of primes.** If $1\le T\le X^C$ for fixed $C$, the number of positive integers at most $X^C$ supported on primes of $T$ is $X^{o(1)}$ uniformly in $T$. Indeed $h=\omega(T)\ll_C\log X/\log\log X$ by $h!\le T$. The sum of the exponents is at most $J=\lfloor C\log_2 X\rfloor$. There are at most $\binom{J+h}{h}$ vectors, whose logarithm is $o(\log X)$ by the bound $(e(J+h)/h)^h$ when $h>0$. This also gives $X^{o(1)}$ partners in the preceding paragraph whenever $n$ is polynomially bounded in $X$.

**Removing a group.** At position $i$ put $x=n+i,y=m+i$. Fix positive coprime integers $a,b$ and form
$$
\frac{x^b}{y^a}=\frac UV,\qquad (U,V)=1.
$$
This removes exactly the primes with valuation pair $(\nu_p(x),\nu_p(y))$ proportional to $(a,b)$. At a neighboring position $i+e$ in the block, $e\in\{1,-1\}$, every prime of $x+e$ divides $y+e$ and is prime to $xy$. Reducing $Vx^b=Uy^a$ gives
$$
\operatorname{rad}(x+e)\mid V(-e)^b-U(-e)^a. \tag{1}
$$
If $U\ne V$ this right hand side is nonzero. For fixed $a,b$ and members polynomially bounded in $X$, knowledge of $U,V$ now leaves only $X^{o(1)}$ possibilities for $x+e$, hence for $n$ and then for $m$ by fixed support. This step uses the actual difference of one between consecutive entries.

## 3. No upper bound on the partner

We prove Theorem 1 for $k=2$. Put $L=\log X$, $H=\log L$, and
$$
W=\left\lfloor\eta (L/H)^{1/3}\right\rfloor
$$
with a sufficiently small absolute constant $\eta>0$. All subsequent estimates are for sufficiently large $X$.

**Many distinct primes.** For $z=W^{1/4}$, the number of pairs with $w>W$ is at most
$$
z^{-W}\sum_{n\le X}(2z)^{\omega(n(n+1))}
\le z^{-W}\sum_{j\le X+1}(4z^2)^{\omega(j)}.
$$
Use Cauchy–Schwarz and $\gcd(n,n+1)=1$ for the second inequality. For $t\ge1$ expansion over squarefree divisors gives
$$
\sum_{j\le X+1}t^{\omega(j)}
\le (X+1)\prod_{p\le X+1}(1+(t-1)/p)
\le (X+1)\exp(O(tH)).
$$
The elementary estimate $\sum_{p\le U}1/p\le e\log(1+\log U)$ follows by comparing with $\log\zeta(1+1/\log U)$. Thus this contribution is at most
$$
(X+1)\exp(-W\log W/4+O(\sqrt W H))
\ll X\exp(-c L^{1/3}H^{2/3}). \tag{2}
$$

**Exponent bound for the other pairs.** Assume $w\le W$. The case $n=1$ is impossible. Apply Matveev's estimate in the rational case, for instance [the Bugeaud–Mignotte–Siksek version reproduced as Theorem 2.1 here](https://mbpapers.math.cas.cz/full/online1st/MB.2025.0035-24.pdf#page=3), to
$$
\prod_{p\mid n(n+1)}p^{\nu_p(m+1)-\nu_p(m)}-1=\frac1m.
$$
All $w$ exponents are nonzero, the bases are at most $X+1$, and the absolute exponents are at most $T=\max(2,\log_2(m+1))$. The field degree is one and we may use the height bounds $\log p$. Thus
$$
\log m\le 1.4\cdot30^{w+3}w^{4.5}(1+\log T)\prod_{p\mid n(n+1)}\log p.
$$
In particular $T\le \exp(O(WH))(1+\log T)$, whence $T\le E=\exp(C_1WH)$ for some absolute $C_1$, using $1+\log T\le2\sqrt T$. This bound is uniform even when $m$ is the larger member by an arbitrary factor.

**Removing one prime.** Put $P=X^{1/(2W)}$. If every prime of $n$ is at most $P$, there are at most $(1+P\log_2 X)^W=X^{1/2+o(1)}$ choices of $n$ by listing its prime-exponent pairs. Each has at most $2^W$ partners.

Otherwise choose a prime $q>P$ of $n$ and put
$$
n=Cq,\qquad m=Bq^s,\qquad s=\nu_q(m).
$$
We remove only one copy of $q$ from $n$. The integer $C$ may still contain $q$. All prime factors of $B$ divide $C$ and $1\le s\le E$. Therefore there are at most $(1+E)^{W+1}$ choices of $B,s$ for each of the at most $X/P$ choices of $C$. Restrict throughout to $C$ with at most $W$ primes.

For each $p\mid n+1$, both $Cq$ and $Bq^s$ are $-1\bmod p$. Consequently
$$
\operatorname{rad}(n+1)\mid K=C^s+(-1)^s B. \tag{3}
$$
If $K=0$, then $s$ is odd and $m=n^s$. The case $s=1$ is excluded. For $s\ge3$, [Bang–Zsigmondy](https://mathworld.wolfram.com/ZsigmondyTheorem.html) at exponent $2s$ gives a prime dividing $n^s+1$ and not $n+1$, except for $n=2,s=3$. This contributes at most one pair.

If $K\ne0$, then $\log|K|\le\log 2+E\log X$, since $B\le\operatorname{rad}(C)^E$. Hence $\omega(|K|)\ll E L$. List at most $W$ primes from $K$ with their exponents at most $\log_2(X+1)$. By (3) this gives at most $(1+O(EL^2))^W$ choices of $n+1$. Once this is known, $q=n/C$ and $m=Bq^s$ are forced. We never need to enumerate the values of $q$.

In total these pairs number at most
$$
X\exp\left(-\frac{L}{2W}+C_2 W^2H\right)+1.
$$
Here $C_2$ is absolute, independent of $\eta$. Taking $C_2\eta^3<1/4$ makes the main term at most $X\exp(-L/(4W))$, smaller than (2) in order of magnitude. This proves Theorem 1.

## 4. A weighted estimate for bounded heights

Suppose $n\le X$, $m\le X^A$ with fixed $A\ge1$. Choose nonnegative real weights $\alpha,\beta,\gamma$ with $\alpha,\beta>0$ such that
$$
\sum_{\substack{a,b\ge1\\(a,b)=1}}
\left(1-\alpha a-\beta b-\gamma\min(a,b)\right)_+\le1. \tag{4}
$$
Only finitely many summands are positive. We claim that
$$
A_k(X,X^A)\le X^{\alpha+A\beta+A\gamma/k+o(1)}. \tag{5}
$$
The weights and $k,A$ are fixed before $X$ tends to infinity.

At each position set $x_i=n+i$, $y_i=m+i$, $g_i=\gcd(x_i,y_i)$ and use logarithms to base $X$. Write $R_i=\log_X\operatorname{rad}(x_i)$. For each positive summand in (4), define $L_i(a,b)$ as the sum of $\log_X p$ over the primes whose two valuations are a positive integer multiple of $(a,b)$. Let $L_i$ be the largest of these masses, allowing zero. If the set is empty take $L_i=0$. We have
$$
R_i-L_i\le \alpha\log_X x_i+\beta\log_X y_i+\gamma\log_X g_i. \tag{6}
$$
Indeed, the excess of the contribution of any prime on the left before subtracting $L_i$, over its contribution on the right, is bounded above by its log weight times the summand of (4) for its reduced pair. Summing these upper bounds costs at most $L_i$ by (4).

Every $g_i$ divides $|m-n|$ and $\gcd(g_i,g_j)\mid |i-j|$ for $i\ne j$. Thus
$$
\prod_i g_i\le\operatorname{lcm}_i(g_i)\prod_{i<j}\gcd(g_i,g_j)
\le |m-n|\prod_{i<j}(j-i).
$$
The first inequality follows by taking valuations, pairing each entry other than a maximum with a maximum. Summing (6) and averaging gives a position with
$$
R_i-L_i\le \alpha+A\beta+A\gamma/k+o(1).
$$

Choose a maximizing pair $(a,b)$ among the **positive** summands, with $(1,1)$ as fallback if there are none. Using a fixed finite set is important for the height of (1). The radical of the reduced numerator times denominator of $x_i^b/y_i^a=U/V$ is at most $X^{R_i-L_i}$. It can be specified by one integer in this range. Once specified, $U,V$ have only $X^{o(1)}$ possibilities by Section 2 since $a,b$ are bounded. For $U\ne V$, (1) now bounds the possibilities for the match by another $X^{o(1)}$.

**The case $U=V$.** Here $x_i=H^a,y_i=H^b$ for an integer $H\ge2$ by coprimality. Let $t=\max(a,b)>u=\min(a,b)$. The bases $H=1$ and equal exponents cannot occur as the entries differ. If there is a right neighbor, the prime supports of $H^t+1$ and $H^u+1$ must agree. A primitive divisor at exponent $2t$ excludes this except possibly $H=2,t=3$. If the position is last, use the left neighbor and a primitive divisor at exponent $t$. The exceptions have $H=2,t=6$ or $t=2$ and $H+1$ a power of two. Thus for the finitely many possible $a,b$ these cases together cost $O(\log X)$, including either ordering and the classical infinite family at length two. This proves (5).

## 5. Selecting the weights

For both members at most $X$, take
$$
J=4(k-1),\qquad \alpha=\beta=J^{-2},\qquad
\gamma=1-(J+2)J^{-2}.
$$
For $\min(a,b)\ge2$ the summand in (4) vanishes, since $\alpha a+\beta b+\gamma\min(a,b)\ge2(1-1/J)\ge1$. At $(1,1)$ it is $1/J$, and at $(1,t),(t,1)$ for $2\le t\le J$ it is $(J+1-t)/J^2$. The sum is exactly one. Substitution gives
$$
2/J^2+\gamma/k
=\frac1k-\frac1{kJ}+\frac{2k-2}{kJ^2}
=\frac1k-\frac1{8k(k-1)}.
$$
This proves Theorem 2.

For general $A\ge1$ take any integer $J\ge5$ strictly greater than $A$ and put
$$
\alpha=1-\frac2{J-1},\qquad \beta=\frac2{J(J-1)},\qquad \gamma=0.
$$
Only $(1,t)$ with $1\le t<J$ contribute, with weights $2(J-t)/(J(J-1))$ summing to one. Hence (5) holds with exponent $1-2(J-A)/(J(J-1))<1$. This proves the general assertion of Theorem 3. For the specific examples and some sharper choices, the following table satisfies (4). The [checker](check_valuation_count.py) sums the positive terms with rational arithmetic.

| $k$ | $A$ | $\alpha$ | $\beta$ | $\gamma$ | exponent in (5) |
|---:|---:|---:|---:|---:|---:|
|2|1|$1/16$|$1/16$|$5/8$|$7/16$|
|2|$3/2$|$1/5$|$2/15$|$4/15$|$3/5$|
|2|2|$7/16$|$1/8$|0|$11/16$|
|3|1|$1/64$|$1/64$|$27/32$|$5/16$|
|3|$3/2$|$1/30$|$1/42$|$163/210$|$16/35$|
|3|$5/3$|$1/22$|$2/77$|$115/154$|$349/693$|
|3|2|$2/27$|$1/27$|$2/3$|$16/27$|
|3|$5/2$|$1/7$|$2/35$|$18/35$|$5/7$|
|3|3|$1/3$|$1/15$|$4/15$|$4/5$|
|3|4|$2/3$|$1/21$|0|$6/7$|

**Limit of this particular estimate when $A=1$.** As a formal valuation distribution at each position, give mass $l=1/(2Jk)$ to each of $(1,1),(1,t),(t,1)$ for $2\le t\le J$, counting $(1,1)$ just once. Give mass $l/2$ to each of $(1,J+1),(J+1,1)$. The total mass and the weighted minimum are both $2Jl=1/k$. Each of the two log heights is $l(J^2/2+2J)=1$. No group has mass greater than $l$, so no choice of weights in (4) can improve (5) on these data. This is a formal distribution, not an integer solution. It isolates the information lost by retaining only the two heights and the gcd bound.

## 6. A stronger bound by the Chinese remainder theorem

**Theorem 4.** For every fixed $k\ge2$ set $h=\lceil 3k/2\rceil$ and $\theta=(h+3)/((h+1)(k+2))$. Then
$$
\boxed{A_k(X,X)\le X^{\theta+o(1)},\qquad
A_2(X,X)\le X^{3/8+o(1)},\quad A_3(X,X)\le X^{5/19+o(1)}.}
$$
In the general bound the exponent at $k=3$ is $4/15$. The last step below improves it to $5/19$. This proof retains information about the spacing of the entries at primes with large valuations. We will use the three inequalities
$$
1/h<\theta<1/k,\qquad
k-2+\theta>\frac{(h-1)(h-2)}{2}(1-k\theta).
$$
The first two follow by substitution. For the last, multiply the difference by $(h+1)(k+2)$. With $j=k-2$ for even $k$, or $j=k-3$ for odd $k$, the result is $3j^3/8+c j^2+15j/2+2$, with $c=13/4$ or $3$ respectively.

By symmetry and dyadic subdivision we can work with $X/2<n\le X$ and $m<n$. These bounds sum geometrically over dyadic blocks for each fixed positive error in the exponent. Fix a small $\varepsilon>0$ with $E=\theta+\varepsilon<1/k$. We bound the block by $X^{E+\varepsilon+o(1)}$. A prime at a position has weight $w_p=\log_X p$ and valuations $r,s$ there, with $r$ for the larger member. Count primes at different positions with multiplicity in all sums below. As in Section 4 put
$$
R_i=\sum_{p\mid x_i} w_p,\quad R=\sum_i R_i,\quad
G=\sum_{i,p}\min(r,s)w_p\le1+o(1).
$$
In particular $R\le G$ and $\sum_{i,p} r w_p=k+o(1)$.

**First reductions.** Pairs with some $R_i\le E+\varepsilon$ cost $X^{E+\varepsilon+o(1)}$ by recording the radical, the corresponding entry and a partner by Section 2. For all remaining pairs, remove those with $R_i-L_i(a,b)\le E$ for any coprime $1\le a,b\le \lceil 3/\varepsilon\rceil$ by the encoding in Section 4, including its exceptional cases. These cost $X^{E+o(1)}$. Thus we may assume
$$
L_i(a,b)\le R_i-E
$$
for **every** reduced pair. Indeed on a slope with either coordinate above $3/\varepsilon$ the mass is at most $(1+o(1))\varepsilon/3$ by the height of that entry. In particular every prime at position $i$ has weight at most $R_i-E$. Each fixed slope has total mass at most $R-kE$.

**Counting via a selection of prime powers.** For any selection of prime powers $p^r$ on the $n$ side, let $c$ be the sum of their weights $w_p$ and $z$ the sum of $r w_p$. We can count the pairs admitting such a selection at exponent
$$
c+(1-z)_+. \tag{7}
$$
More precisely, if this quantity is at most a fixed $b+o(1)$ uniformly, the count is $\le X^{b+o(1)}$. Sort $c,z$ into bins of width $1/\log X$ at a cost of $(\log X)^{O_k(1)}$. Record the product of the selected primes, one copy per selected position, at cost $X^{c+o(1)}$. Assign the primes and their powers to positions in $X^{o(1)}$ ways by the prescribed-support count applied at each of the $k$ positions. The congruences $n\equiv-i\bmod p^r$ determine $n$ modulo the lcm of the selected powers. Its size is at least $X^z/\prod_{i<j}(j-i)$ by the gcd argument of Section 4. This leaves $O_k(1+X^{1-z})$ choices for $n$ and $X^{o(1)}$ partners per choice.

**Reaching the height.** Order the positions by decreasing $R_i$ and take all $r\ge h$ on the $n$ side, one position at a time, in decreasing order of $r$ within each position. Suppose the running total of $r w_p$ reaches 1. If it does so within the first position, the selected cost is at most $(1+o(1))/h$ since all powers at that position divide $x_i$. Otherwise write $z,c$ for the totals just before reaching 1 and $w$ for the weight of the last prime. It satisfies
$$
w\le (R-kE)/2\le (1-kE)/2+o(1)
$$
since the last position has a predecessor with $R_i$ at least as large. Applying (7) before and after the last prime gives a choice of cost at most $c+\min(w,1-z)$.

To exploit this choice, put $B=1-kE$. We claim
$$
(h+1)c\le z+B-w+o(1).
$$
Only preceding primes with $r=h$ can contribute positively to $(h+1)c-z$. Among all positions those with $r=h,s=1$ have total weight at most $R-kE$ by the slope bound, and those with $r=h,s\ge2$ at most $G-R$. We can save $w$ from the sum of these bounds. If the last prime has $r=h$ it was not yet included and belongs to one of the two groups. If its exponent is larger, no exponent $h$ has yet been used at this position by the specified order. Thus in bounding the first group we can omit this position's allowance $R_i-E\ge w$. This proves the claim.

Since $z+(h+1)\min(w,1-z)\le1+hw$, the cost is at most
$$
\frac{1+B+(h-1)w}{h+1}+o(1)
\le \frac1{h+1}+\frac{1-kE}{2}+o(1)\le E+o(1).
$$

**When the height is not reached.** Take all $r\ge h$ in (7). Unless the cost is at most $E$, we have $\sum_{r\ge h}(r-1)w_p<1-E$. Subtracting from the total height gives
$$
k-1+E\le R+\sum_{2\le r<h}(r-1)w_p+o(1).
$$
For each $r$ in this sum, the primes with $s=1$ have weight at most $R-kE$. All those with $s\ge2$ combined have weight at most $G-R$. With $C=(h-1)(h-2)/2$ the right side is at most
$$
R+C(R-kE)+(h-2)(G-R)+o(1)
\le 1+C(1-kE)+o(1).
$$
Here $1+C-(h-2)\ge0$. This contradicts the strict inequality at the start of this section since $E>\theta$. Letting $\varepsilon$ tend to zero proves the general bound.

**Improvement at length three.** Repeat the argument with $h=5$, $E=5/19+\varepsilon$ and small $\varepsilon>0$. The case of not reaching the height still gives a contradiction since $2+E>1+6(1-3E)$. For the crossing case change the order of the positions. Sort them by the largest individual weight of a prime with $r\ge5$ at that position, in decreasing order, taking zero for an empty position. Within a position keep the original decreasing order of exponents.

Crossing in the first position costs at most $1/5+o(1)$. Otherwise there is a prime at a preceding position of weight $w'\ge w$ and exponent $r'\ge5$. Since these two positions are distinct,
$$
w+w'\le R-3E\le B+o(1),\qquad B=1-3E<E.
$$
If $8w\ge1-E$, select just these two powers. Their combined excess $(r-1)w+(r'-1)w'$ is at least $1-E$, so the cost in (7), the maximum of the selected weight and one minus the excess, is at most $E+o(1)$. If $8w<1-E$, the proof of $6c\le z+B-w+o(1)$ is unchanged because it used only the order within a position. Stopping before or after the last prime now costs at most
$$
\frac{1+B+4w}{6}+o(1)
\le \frac{1+B+(1-E)/2}{6}+o(1)
=\frac{5-7E}{12}+o(1)\le E+o(1).
$$
This proves the sharpened bound and finishes Theorem 4.

## 7. A second bound when the normalized difference is small

Take $n<m$, $n\le X$ and length two. Put $g_i=\gcd(n+i,m+i)$ for $i=0,1$. Since the gcds are coprime,
$$
t=\frac{m-n}{g_0 g_1}
$$
is a positive integer. For $1\le T\le X^C$ with fixed $C$, the number of these pairs with $t\le T$ is
$$
\ll (XT)^{1/2} X^{o(1)}. \tag{8}
$$
Here $m\le X+TX(X+1)$ is polynomially bounded. Write $a=n/g_0$, $b=(n+1)/g_1$ and $D=\operatorname{rad}(ab)$.

First fix $D\le Z$ and $t$. By the prescribed-support count there are $X^{o(1)}$ choices of $a,b$. Every prime of $m/g_0=a+t g_1$ divides $n$ by matching, and hence divides $ab+t$ by multiplication by $b$ and reduction using $bg_1=n+1$. Thus there are only $X^{o(1)}$ possible values of $a+t g_1$, each determining $g_1,n,m$ given $a,b,t$. The cost is at most $TZ X^{o(1)}$ for $Z\ge1$.

For $D>Z$ apply Section 2 with the fixed pair $(2,1)$ at both positions. Let $S_i=\operatorname{rad}(U_iV_i)$ for the reduced fraction $U_i/V_i=(n+i)/(m+i)^2$. Prime by prime we have
$$
D^2 S_0 S_1\mid n(n+1).
$$
Indeed, for lower and upper valuations $r,s\ge1$ a prime contributes $2\mathbf1_{r>s}+\mathbf1_{r\ne2s}$ to the valuation on the left. This is at most $r$ even when $r=2$, because a fall then forces $s=1$. At one position $S_i\le (X+1)/Z$, and the numerator and denominator cannot be equal since $n<m$. By (1) the cost is $\ll (X/Z)X^{o(1)}$ for $1\le Z\le X$. Choose $Z=\sqrt{X/T}$ when $T\le X$. For $T>X$ the count by fixed support is at most $X^{1+o(1)}$. This proves (8).

**Conditional consequence for length two.** If one invokes the usual abc bound with arbitrary positive epsilon, then $m+1\ll_\varepsilon \operatorname{rad}(m(m+1))^{1+\varepsilon}$ by taking the coprime summands $m$ and $1$. The radical equals $\operatorname{rad}(n(n+1))\le g_0g_1$. Thus $t\ll_\varepsilon (X+1)^{2\varepsilon}$ and (8) gives an exponent of $1/2+o(1)$ for the larger partners. The smaller partners already satisfy Theorem 2. This observation is separate from all unconditional estimates above.

## 8. Why the congruence issue remains

The [independent ratios](PRIMITIVE_PAIRS.md) give necessary conditions. Even four independent ratios modulo every prime degree can coexist with the local tests in the [primitive-change construction](PRIMITIVE_BARRIER.md), subject to its hypotheses. Here is the refinement.

In Sections 3–4 of that construction take the block size large. In each block the possible vectors of changes modulo any prime $\ell$ have image dimension at least $k-|R|-2$ with $k$ now denoting the block size in the notation there, hence at least two. Require a **nonconstant** vector instead of a nonzero vector. In parity the earlier selected vector already has this property. For the odd primes dividing the period $B$ of that construction this works in the same CRT step by avoiding the one-dimensional space of constants, including when $\ell$ divides $B$ but not $T$.

For clarity, at each selected prime in the set $A$, which is coprime to $B$, the lifting step there fixes the first exponent to 1 modulo the prime, uses the second exponent for the lift, and can fix a third exponent to 0 modulo the prime before doing that lift. In the final step of adding multiples of the full period $L=B\prod_{p\in A}p^a$, make the first two exponents distinct. For every prime outside that period dividing their difference, choose the third exponent different from the first modulo that prime. Nonconstancy modulo every prime implies the original gcd condition. The same CRT step gives arbitrarily large positive exponents.

Each starting entry is squarefree in that construction. The odd primes in a chosen block therefore have rows $(1,1+e_p)$, where $e_p$ are the changes. Nonconstancy modulo each prime makes these rows span the full plane over each prime field. The first and last blocks alone then give rank four for the two adjacent ratios in each of the two rows of numbers, by their disjoint supports. The removal of actual starts by square classes in the earlier construction is unchanged.

This is a statement about local witnesses which can vary with the modulus. They need only be consecutive modulo that modulus. For actual matches, the counting proofs exploit both size and exact consecutiveness. The estimates still permit isolated exceptions and imply no nonexistence theorem for #850.

## 9. Reproduction

Run [check_valuation_count.py](check_valuation_count.py) with Python 3. It tests the weight table and the formal distributions by exact fractions. It checks the critical exponents of Section 6 and the local inequalities for $1\le r,s\le100$. It also verifies the encodings and divisibilities against all length-two matches with $n<m\le200000$, including members of the exceptional family. The [output](check_valuation_count.log) is a consistency check. The asymptotic statements follow from the arguments above.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo Cebrián Fraile's direction. Independent mathematical review is pending. No priority claim is made.
